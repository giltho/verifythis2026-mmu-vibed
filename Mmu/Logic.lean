import Mmu.Invariant

/-! # A small rely/guarantee logic

The proof instruments the machine with a *ghost* map recording which process owns which page.
A process may assume (`Rely`) that nobody touches what it owns, and must guarantee the same
to all others (`Guar`). The logic is parameterised by the actual interference relation `R`:
instantiated with `Rely p` we get concurrent correctness, with `Eq` sequential correctness. -/

namespace Mmu

/-- Base address of the page containing `a`. -/
abbrev pg (a : u32) : u32 := (a >>> 10) <<< 10

/-- Instrumented state. -/
structure St where
  m : Machine
  o : u32 → Option u32     -- base address of a page ↦ owning process

/-- Process `p` owns the word at `a`: it is in its top-level directory or in one of its pages. -/
def Own (s : St) (p a : u32) : Prop :=
  a % 4 = 0 ∧ (s.o (pg a) = some p ∨ (a < 1024 ∧ a >>> 8 = p))

/-- Global well-formedness of the allocator state. -/
structure J (s : St) : Prop where
  m_aligned : s.m.m_next % 1024 = 0
  m_lower : 1024 ≤ s.m.m_next
  m_upper : s.m.m_next ≤ h_start
  h_aligned : s.m.h_next % 1024 = 0
  h_lower : h_start ≤ s.m.h_next
  owned : ∀ b p, s.o b = some p →
    b % 1024 = 0 ∧ ((1024 ≤ b ∧ b < s.m.m_next) ∨ (h_start ≤ b ∧ b < s.m.h_next))

/-- Address range for a kind of page, irrespective of the bump pointers. -/
def Kind : Node → u32 → Prop
  | .heap _ _ _, a => h_start ≤ a
  | _, a => 1024 ≤ a ∧ a < h_start

/-- Process-local invariant: `p`'s page tables form a tree of pages that it owns. -/
structure L (p : u32) (s : St) : Prop where
  owned : ∀ nd a, nd.Valid → node s.m p nd = some a → s.o a = some p ∧ Kind nd a
  inj : ∀ nd nd' a, nd.Valid → nd'.Valid →
    node s.m p nd = some a → node s.m p nd' = some a → nd = nd'

/-- A step that leaves everything owned by `p` alone. -/
structure Frame (p : u32) (s s' : St) : Prop where
  own : ∀ a, Own s p a → Own s' p a ∧ s'.m.mem.read_u32 a = s.m.mem.read_u32 a
  owner : ∀ b, s'.o b = some p ↔ s.o b = some p
  m_mono : s.m.m_next ≤ s'.m.m_next
  h_mono : s.m.h_next ≤ s'.m.h_next

/-- What `p` may assume about steps of the other processes: they leave what `p` owns alone,
and respect the locks. -/
structure Rely (p : u32) (s s' : St) : Prop extends Frame p s s' where
  m_lock : s.m.m_lock = some p → s'.m.m_lock = some p ∧ s'.m.m_next = s.m.m_next
  h_lock : s.m.h_lock = some p → s'.m.h_lock = some p ∧ s'.m.h_next = s.m.h_next

theorem Frame.refl (p s) : Frame p s s :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩

theorem Frame.trans {p s t u} (h : Frame p s t) (g : Frame p t u) : Frame p s u where
  own a ha := ⟨(g.own a (h.own a ha).1).1, (g.own a (h.own a ha).1).2.trans (h.own a ha).2⟩
  owner b := (g.owner b).trans (h.owner b)
  m_mono := BitVec.le_trans h.m_mono g.m_mono
  h_mono := BitVec.le_trans h.h_mono g.h_mono

theorem Rely.refl (p s) : Rely p s s := ⟨Frame.refl p s, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩

theorem Rely.trans {p s t u} (h : Rely p s t) (g : Rely p t u) : Rely p s u where
  toFrame := h.toFrame.trans g.toFrame
  m_lock hl := ⟨(g.m_lock (h.m_lock hl).1).1, (g.m_lock (h.m_lock hl).1).2.trans (h.m_lock hl).2⟩
  h_lock hl := ⟨(g.h_lock (h.h_lock hl).1).1, (g.h_lock (h.h_lock hl).1).2.trans (h.h_lock hl).2⟩

/-- What `p` guarantees to the others in the concurrent setting. -/
def Guar (p : u32) (s s' : St) : Prop := ∀ q, q ≠ p → Rely q s s'

/-- What `p` guarantees to the others in the sequential setting (where locks are not used). -/
def SeqGuar (p : u32) (s s' : St) : Prop := ∀ q, q ≠ p → Frame q s s'

theorem Guar.refl (p s) : Guar p s s := fun q _ => Rely.refl q s

/-- Weakest precondition of a program run by `p` under interference `R`, with guarantee `G`. `J` and `L p` must be
re-established by *every* atomic step, not just at the end. -/
def wp (R G : St → St → Prop) (p : u32) {α} :
    Prog α → (α → St → Prop) → (Err → St → Prop) → St → Prop
  | .pure a, Q, _, s => Q a s
  | .fail e, _, E, s => E e s
  | .op o k, Q, E, s => ∀ s', R s s' → J s' → L p s' → ∀ r m', o.exec p s'.m = some (r, m') →
      ∃ o', J ⟨m', o'⟩ ∧ L p ⟨m', o'⟩ ∧ G s' ⟨m', o'⟩ ∧ wp R G p (k r) Q E ⟨m', o'⟩

section Rules
variable {R G : St → St → Prop} {p : u32} {α β : Type}

theorem wp_mono {x : Prog α} {Q Q' : α → St → Prop} {E E' : Err → St → Prop} {s}
    (h : wp R G p x Q E s) (hQ : ∀ a s, Q a s → Q' a s) (hE : ∀ e s, E e s → E' e s) :
    wp R G p x Q' E' s := by
  induction x generalizing s with
  | pure a => exact hQ _ _ h
  | fail e => exact hE _ _ h
  | op o k ih =>
    intro s' hR hJ hL r m' he
    obtain ⟨o', a, b, c, d⟩ := h s' hR hJ hL r m' he
    exact ⟨o', a, b, c, ih r d⟩

theorem wp_bind {x : Prog α} {f : α → Prog β} {Q E s}
    (h : wp R G p x (fun a s => wp R G p (f a) Q E s) E s) : wp R G p (x >>= f) Q E s := by
  induction x generalizing s with
  | pure a => exact h
  | fail e => exact h
  | op o k ih =>
    intro s' hR hJ hL r m' he
    obtain ⟨o', a, b, c, d⟩ := h s' hR hJ hL r m' he
    exact ⟨o', a, b, c, ih r d⟩

theorem wp_pure {a : α} {Q E s} (h : Q a s) : wp R G p (pure a) Q E s := h

theorem wp_require {c : Prop} [Decidable c] {e Q} {E : Err → St → Prop} {s}
    (ht : c → Q () s) (hf : ¬c → E e s) : wp R G p (require c e) Q E s := by
  unfold require; split
  · exact ht ‹_›
  · exact hf ‹_›

/-- Loop rule for `for i in range n`, with possible early exit. -/
theorem wp_range {n : Nat} {b0 : β} {f : Nat → β → Prog (ForInStep β)} {Q E s}
    (I : Nat → St → Prop) (h0 : I 0 s)
    (hstep : ∀ i, i < n → ∀ s, I i s → wp R G p (f i b0) (fun r s' =>
      match r with
      | .yield b => b = b0 ∧ I (i + 1) s'
      | .done b => Q b s') E s)
    (hend : ∀ s, I n s → Q b0 s) :
    wp R G p (forIn (range n) b0 f) Q E s := by
  have key : ∀ m i s, i + m = n → I i s → wp R G p (forIn (List.range' i m) b0 f) Q E s := by
    intro m
    induction m with
    | zero => intro i s hi h; simp at hi; subst hi; exact hend _ h
    | succ m ih =>
      intro i s hi h
      rw [List.range'_succ, List.forIn_cons]
      refine wp_bind (wp_mono (hstep i (by omega) s h) ?_ (fun _ _ h => h))
      intro r s' h'
      cases r with
      | done b => exact h'
      | yield b => obtain ⟨rfl, h'⟩ := h'; exact ih (i + 1) s' (by omega) h'
  rw [range, List.range_eq_range']
  exact key n 0 s (by omega) h0

theorem wp_read {a : u32} {Q E s} (hR : ∀ s s', R s s' → Rely p s s')
    (hG : ∀ s s', Guar p s s' → G s s') (ho : Own s p a)
    (h : ∀ s', R s s' → J s' → L p s' → Q (s.m.mem.read_u32 a) s') :
    wp R G p (read_u32 a) Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨s'.o, hJ, hL, hG _ _ (Guar.refl _ _), ?_⟩
  show Q _ _
  rw [((hR _ _ hs).own a ho).2]
  exact h s' hs hJ hL

/-- State after a write. -/
abbrev St.write (s : St) (a v : u32) : St := ⟨{ s.m with mem := s.m.mem.write_u32 a v }, s.o⟩

theorem Own.disjoint {s p q a b} (hJ : J s) (ha : Own s p a) (hb : Own s q b) (h : q ≠ p) :
    b ≠ a := by
  rintro rfl
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha] at hb; injection hb with hb; exact h hb.symm
  · have := (hJ.owned _ _ ha).2; bv_decide
  · have := (hJ.owned _ _ hb).2; bv_decide
  · exact h (hb.2.symm.trans ha.2)

theorem guar_write {s p a v} (hJ : J s) (ho : Own s p a) : Guar p s (s.write a v) :=
  fun _ hq => ⟨⟨fun _ hb => ⟨hb, Mem.read_write_ne _ _ _ _ ho.1 hb.1 (ho.disjoint hJ hb hq)⟩,
    fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩

theorem wp_write {a v : u32} {Q E s} (hG : ∀ s s', Guar p s s' → G s s')
    (h : ∀ s', R s s' → J s' → L p s' →
      Own s' p a ∧ L p (s'.write a v) ∧ Q () (s'.write a v)) :
    wp R G p (write_u32 a v) Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨h1, h2, h3⟩ := h s' hs hJ hL
  exact ⟨s'.o, ⟨hJ.1, hJ.2, hJ.3, hJ.4, hJ.5, hJ.6⟩, h2, hG _ _ (guar_write hJ h1), h3⟩

end Rules

/-! ## Page tables only depend on owned memory -/

/-- Address of the entry that determines `node s nd`. -/
def slot (M : Machine) (p : u32) : Node → Option u32
  | .mid k => some (p * 256 + k * 4)
  | .leaf k i => (node M p (.mid k)).map (· + i * 4)
  | .heap k i j => (node M p (.leaf k i)).map (· + j * 4)

theorem node_eq_slot (M p nd) :
    node M p nd = (slot M p nd).bind fun x => ent (M.mem.read_u32 x) := by
  cases nd with
  | mid k => simp only [node, slot, Option.bind_some]
  | leaf k i => simp only [slot, Option.bind_map]; conv => { lhs; rw [node] }; rfl
  | heap k i j => simp only [slot, Option.bind_map]; conv => { lhs; rw [node] }; rfl

theorem slot_own {p s nd x} (hp : p < 4) (hL : L p s) (hv : nd.Valid)
    (h : slot s.m p nd = some x) : Own s p x := by
  cases nd with
  | mid k =>
    injection h with h; subst h
    have hv : k < 64 := hv
    exact ⟨by bv_decide, .inr ⟨by bv_decide, by bv_decide⟩⟩
  | leaf k i =>
    simp only [slot, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    have al := node_aligned h
    have ⟨ho, _⟩ := hL.owned (.mid k) a hv.1 h
    have hi := hv.2
    refine ⟨by bv_decide, .inl ?_⟩
    rw [show pg (a + i * 4) = a by bv_decide]; exact ho
  | heap k i j =>
    simp only [slot, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    have al := node_aligned h
    have ⟨ho, _⟩ := hL.owned (.leaf k i) a ⟨hv.1, hv.2.1⟩ h
    have hi := hv.2.2
    refine ⟨by bv_decide, .inl ?_⟩
    rw [show pg (a + j * 4) = a by bv_decide]; exact ho

/-- If memory agrees on all slots, the trees are the same. -/
theorem node_congr' {M M' : Machine} {p : u32}
    (h : ∀ nd x, nd.Valid → slot M p nd = some x → M'.mem.read_u32 x = M.mem.read_u32 x) :
    ∀ nd : Node, nd.Valid → node M' p nd = node M p nd := by
  have step : ∀ nd : Node, nd.Valid → slot M' p nd = slot M p nd → node M' p nd = node M p nd := by
    intro nd hv he
    rw [node_eq_slot, node_eq_slot, he]
    cases hs : slot M p nd with
    | none => rfl
    | some x => simp only [Option.bind_some]; rw [h nd x hv hs]
  have mid : ∀ k : u32, k < 64 → node M' p (.mid k) = node M p (.mid k) :=
    fun k hk => step (.mid k) hk rfl
  have leaf : ∀ k i : u32, k < 64 → i < 256 → node M' p (.leaf k i) = node M p (.leaf k i) :=
    fun k i hk hi => step (.leaf k i) ⟨hk, hi⟩ (by simp only [slot]; rw [mid k hk])
  intro nd hv
  cases nd with
  | mid k => exact mid k hv
  | leaf k i => exact leaf k i hv.1 hv.2
  | heap k i j =>
    exact step (.heap k i j) hv (by simp only [slot]; rw [leaf k i hv.1 hv.2.1])

/-- What `p` knows to be preserved, by others as well as by its own page allocations. -/
structure Ext (p : u32) (s s' : St) : Prop where
  own : ∀ a, Own s p a → Own s' p a ∧ s'.m.mem.read_u32 a = s.m.mem.read_u32 a
  owner : ∀ b, s.o b = some p → s'.o b = some p
  h_mono : s.m.h_next ≤ s'.m.h_next

theorem Frame.ext {p s s'} (h : Frame p s s') : Ext p s s' :=
  ⟨h.own, fun b => (h.owner b).2, h.h_mono⟩

theorem Ext.refl (p s) : Ext p s s := (Frame.refl p s).ext

theorem Ext.trans {p s t u} (h : Ext p s t) (g : Ext p t u) : Ext p s u where
  own a ha := ⟨(g.own a (h.own a ha).1).1, (g.own a (h.own a ha).1).2.trans (h.own a ha).2⟩
  owner b hb := g.owner b (h.owner b hb)
  h_mono := BitVec.le_trans h.h_mono g.h_mono

theorem Ext.node {p s s'} (hp : p < 4) (hL : L p s) (h : Ext p s s') :
    ∀ nd : Node, nd.Valid → node s'.m p nd = node s.m p nd :=
  node_congr' fun _ _ hv hs => (h.own _ (slot_own hp hL hv hs)).2

theorem L.ext {p s s'} (hp : p < 4) (hL : L p s) (h : Ext p s s') : L p s' where
  owned nd a hv hn := by
    rw [h.node hp hL nd hv] at hn
    exact ⟨h.owner a (hL.owned nd a hv hn).1, (hL.owned nd a hv hn).2⟩
  inj nd nd' a hv hv' hn hn' := by
    rw [h.node hp hL nd hv] at hn
    rw [h.node hp hL nd' hv'] at hn'
    exact hL.inj nd nd' a hv hv' hn hn'

/-! Address arithmetic of table entries. -/

theorem root_ne_entry {p k a i : u32} (hp : p < 4) (hk : k < 64) (hi : i < 256)
    (al : a % 1024 = 0) (lo : 1024 ≤ a) : p * 256 + k * 4 ≠ a + i * 4 := by bv_decide

theorem root_inj {p k k' : u32} (hp : p < 4) (hk : k < 64) (hk' : k' < 64)
    (h : p * 256 + k * 4 = p * 256 + k' * 4) : k = k' := by bv_decide

theorem entry_inj {a b i j : u32} (ha : a % 1024 = 0) (hb : b % 1024 = 0) (hi : i < 256)
    (hj : j < 256) (h : a + i * 4 = b + j * 4) : a = b ∧ i = j := by
  constructor <;> bv_decide

/-- Distinct positions are determined by distinct entries. -/
theorem slot_inj {p s nd nd' x} (hp : p < 4) (hL : L p s) (hv : nd.Valid) (hv' : nd'.Valid)
    (h : slot s.m p nd = some x) (h' : slot s.m p nd' = some x) : nd = nd' := by
  have root : ∀ (nd : Node) (a k i : u32), nd.Valid → node s.m p nd = some a → k < 64 →
      i < 256 → p * 256 + k * 4 ≠ a + i * 4 := by
    intro nd a k i hv hn hk hi
    have al := node_aligned hn
    have hK := (hL.owned nd a hv hn).2
    have lo : 1024 ≤ a := by
      cases nd with
      | mid k => exact hK.1
      | leaf k i => exact hK.1
      | heap k i j => exact BitVec.le_trans (by decide) hK
    exact root_ne_entry hp hk hi al lo
  cases nd with
  | mid k =>
    injection h with h; subst h
    have hk : k < 64 := hv
    cases nd' with
    | mid k' =>
      injection h' with h'
      have hk' : k' < 64 := hv'
      have : k = k' := root_inj hp hk hk' h'.symm
      rw [this]
    | leaf k' i' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a, h', e⟩ := h'
      exact absurd e.symm (root (.mid k') a k i' hv'.1 h' hk hv'.2)
    | heap k' i' j' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a, h', e⟩ := h'
      exact absurd e.symm (root (.leaf k' i') a k j' ⟨hv'.1, hv'.2.1⟩ h' hk hv'.2.2)
  | leaf k i =>
    simp only [slot, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    cases nd' with
    | mid k' =>
      injection h' with e
      exact absurd e (root (.mid k) a k' i hv.1 h hv' hv.2)
    | leaf k' i' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a', h', e⟩ := h'
      obtain ⟨rfl, rfl⟩ := entry_inj (node_aligned h') (node_aligned h) hv'.2 hv.2 e
      cases hL.inj (.mid k) (.mid k') _ hv.1 hv'.1 h h'; rfl
    | heap k' i' j' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a', h', e⟩ := h'
      obtain ⟨rfl, rfl⟩ := entry_inj (node_aligned h') (node_aligned h) hv'.2.2 hv.2 e
      cases hL.inj (.mid k) (.leaf k' i') _ hv.1 ⟨hv'.1, hv'.2.1⟩ h h'
  | heap k i j =>
    simp only [slot, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    cases nd' with
    | mid k' =>
      injection h' with e
      exact absurd e (root (.leaf k i) a k' j ⟨hv.1, hv.2.1⟩ h hv' hv.2.2)
    | leaf k' i' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a', h', e⟩ := h'
      obtain ⟨rfl, rfl⟩ := entry_inj (node_aligned h') (node_aligned h) hv'.2 hv.2.2 e
      cases hL.inj (.leaf k i) (.mid k') _ ⟨hv.1, hv.2.1⟩ hv'.1 h h'
    | heap k' i' j' =>
      simp only [slot, Option.map_eq_some_iff] at h'
      obtain ⟨a', h', e⟩ := h'
      obtain ⟨rfl, rfl⟩ := entry_inj (node_aligned h') (node_aligned h) hv'.2.2 hv.2.2 e
      cases hL.inj (.leaf k i) (.leaf k' i') _ ⟨hv.1, hv.2.1⟩ ⟨hv'.1, hv'.2.1⟩ h h'; rfl

/-- A page owned by `p`, filled with zeros, and not (yet) part of `p`'s tree. -/
structure Fresh (p a : u32) (s : St) : Prop where
  aligned : a % 1024 = 0
  owned : s.o a = some p
  zero : ∀ i : u32, i < 256 → s.m.mem.read_u32 (a + i * 4) = 0
  unlinked : ∀ nd : Node, nd.Valid → node s.m p nd ≠ some a

theorem own_page {s p a i} (hi : i < 256) (al : a % 1024 = 0) (h : s.o a = some p) :
    Own s p (a + i * 4) :=
  ⟨by bv_decide, .inl (by rw [show pg (a + i * 4) = a by bv_decide]; exact h)⟩

theorem Fresh.ext {p a s s'} (hp : p < 4) (hL : L p s) (hF : Fresh p a s) (h : Ext p s s') :
    Fresh p a s' where
  aligned := hF.aligned
  owned := h.owner a hF.owned
  zero i hi := by rw [(h.own _ (own_page hi hF.aligned hF.owned)).2]; exact hF.zero i hi
  unlinked nd hv := by rw [h.node hp hL nd hv]; exact hF.unlinked nd hv

/-- Slots are never inside an unlinked page. -/
theorem slot_ne_unlinked {p s a nd x} (hp : p < 4) (hJ : J s) (al : a % 1024 = 0)
    (ho : s.o a = some p) (hu : ∀ nd : Node, nd.Valid → node s.m p nd ≠ some a)
    (hv : nd.Valid) (hs : slot s.m p nd = some x) {i : u32} (hi : i < 256) : x ≠ a + i * 4 := by
  rintro rfl
  have hr := (hJ.owned _ _ ho).2
  cases nd with
  | mid k =>
    injection hs with hs
    have hk : k < 64 := hv
    bv_decide
  | leaf k i' =>
    simp only [slot, Option.map_eq_some_iff] at hs
    obtain ⟨b, hs, e⟩ := hs
    have al' := node_aligned hs
    have hi' := hv.2
    have : b = a := by bv_decide
    subst this; exact hu (.mid k) hv.1 hs
  | heap k i' j' =>
    simp only [slot, Option.map_eq_some_iff] at hs
    obtain ⟨b, hs, e⟩ := hs
    have al' := node_aligned hs
    have hi' := hv.2.2
    have : b = a := by bv_decide
    subst this; exact hu (.leaf k i') ⟨hv.1, hv.2.1⟩ hs

/-- **Key lemma**: writing a pointer to a fresh page into an absent entry changes the tree at
exactly that position. -/
theorem link {p s a nd x} (hp : p < 4) (hJ : J s) (hL : L p s) (hF : Fresh p a s)
    (hv : nd.Valid) (hs : slot s.m p nd = some x) (hn : node s.m p nd = none) :
    ∀ nd' : Node, nd'.Valid →
      (nd' = nd → node (s.write x (a ||| 1)).m p nd' = some a) ∧
      (nd' ≠ nd → node (s.write x (a ||| 1)).m p nd' = node s.m p nd') := by
  have hox := slot_own hp hL hv hs
  -- reading the slot of a position whose parent is unaffected
  have step : ∀ nd' : Node, nd'.Valid → slot (s.write x (a ||| 1)).m p nd' = slot s.m p nd' →
      (nd' = nd → node (s.write x (a ||| 1)).m p nd' = some a) ∧
      (nd' ≠ nd → node (s.write x (a ||| 1)).m p nd' = node s.m p nd') := by
    intro nd' hv' he
    constructor
    · rintro rfl
      rw [node_eq_slot, he, hs]
      simp only [Option.bind_some, Mem.read_write_same]
      exact ent_link hF.aligned
    · intro hne
      rw [node_eq_slot, node_eq_slot (M := s.m), he]
      cases hs' : slot s.m p nd' with
      | none => rfl
      | some y =>
        have hxy : y ≠ x := by rintro rfl; exact hne (slot_inj hp hL hv' hv hs' hs)
        simp only [Option.bind_some]
        rw [Mem.read_write_ne _ _ _ _ hox.1 (slot_own hp hL hv' hs').1 hxy]
  -- reading through the fresh page
  have fresh : ∀ i : u32, i < 256 → ent ((s.write x (a ||| 1)).m.mem.read_u32 (a + i * 4)) = none := by
    intro i hi
    have hne := slot_ne_unlinked hp hJ hF.aligned hF.owned hF.unlinked hv hs hi
    rw [Mem.read_write_ne _ _ _ _ hox.1 (own_page hi hF.aligned hF.owned).1 hne.symm,
      hF.zero i hi]
    exact ent_zero
  have mid := fun (k : u32) (hk : k < 64) => step (.mid k) hk rfl
  have leaf : ∀ k i : u32, k < 64 → i < 256 →
      (Node.leaf k i = nd → node (s.write x (a ||| 1)).m p (.leaf k i) = some a) ∧
      (Node.leaf k i ≠ nd →
        node (s.write x (a ||| 1)).m p (.leaf k i) = node s.m p (.leaf k i)) := by
    intro k i hk hi
    by_cases hm : Node.mid k = nd
    · subst hm
      refine ⟨nofun, fun _ => ?_⟩
      rw [node, (mid k hk).1 rfl, node, hn]
      exact fresh i hi
    · exact step _ ⟨hk, hi⟩ (by simp only [slot]; rw [(mid k hk).2 hm])
  intro nd' hv'
  cases nd' with
  | mid k => exact mid k hv'
  | leaf k i => exact leaf k i hv'.1 hv'.2
  | heap k i j =>
    by_cases hm : Node.leaf k i = nd
    · subst hm
      refine ⟨nofun, fun _ => ?_⟩
      rw [node, (leaf k i hv'.1 hv'.2.1).1 rfl, node, hn]
      exact fresh j hv'.2.2
    · exact step _ hv' (by simp only [slot]; rw [(leaf k i hv'.1 hv'.2.1).2 hm])

/-- Linking a fresh page of the right kind preserves the process invariant. -/
theorem L.link {p s a nd x} (hp : p < 4) (hJ : J s) (hL : L p s) (hF : Fresh p a s)
    (hv : nd.Valid) (hs : slot s.m p nd = some x) (hn : node s.m p nd = none) (hK : Kind nd a) :
    L p (s.write x (a ||| 1)) := by
  have hl := Mmu.link hp hJ hL hF hv hs hn
  constructor
  · intro nd' b hv' h
    by_cases e : nd' = nd
    · rw [(hl nd' hv').1 e] at h; injection h with h; subst h; subst e; exact ⟨hF.owned, hK⟩
    · rw [(hl nd' hv').2 e] at h; exact hL.owned nd' b hv' h
  · intro n1 n2 b h1 h2 e1 e2
    by_cases c1 : n1 = nd <;> by_cases c2 : n2 = nd
    · rw [c1, c2]
    · rw [(hl n1 h1).1 c1] at e1; rw [(hl n2 h2).2 c2] at e2
      injection e1 with e1; subst e1; exact absurd e2 (hF.unlinked n2 h2)
    · rw [(hl n1 h1).2 c1] at e1; rw [(hl n2 h2).1 c2] at e2
      injection e2 with e2; subst e2; exact absurd e1 (hF.unlinked n1 h1)
    · rw [(hl n1 h1).2 c1] at e1; rw [(hl n2 h2).2 c2] at e2
      exact hL.inj n1 n2 b h1 h2 e1 e2

end Mmu
