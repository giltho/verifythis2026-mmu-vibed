import Mmu.Helpers

/-! # Correctness of Listing 5, for any interference and any correct page allocators -/

namespace Mmu

/-- Invariant of all three loops of `alloc`, started in machine `M0`: the mapping of `p` is
unchanged so far and `new` is a fresh heap page. -/
structure Base (p : u32) (M0 : Machine) (new : u32) (s : St) : Prop where
  l : L p s
  same : ∀ k i j, (Node.heap k i j).Valid → node s.m p (.heap k i j) = node M0 p (.heap k i j)
  fresh : Fresh p new s
  lo : h_start ≤ new
  since : M0.h_next ≤ new
  hi : new < s.m.h_next

theorem Base.ext {p M0 new s s'} (hp : p < 4) (B : Base p M0 new s) (h : Ext p s s') :
    Base p M0 new s' :=
  ⟨B.l.ext hp h, fun k i j hv => (h.node hp B.l _ hv).trans (B.same k i j hv),
    B.fresh.ext hp B.l h, B.lo, B.since, lt_of_lt_of_le' B.hi h.h_mono⟩

/-- Ghost postcondition of `alloc`, when it returns `v`. -/
structure Post' (p : u32) (M0 : Machine) (v new : u32) (s : St) : Prop where
  l : L p s
  v_aligned : v % 1024 = 0
  aligned : new % 1024 = 0
  lo : h_start ≤ new
  since : M0.h_next ≤ new
  hi : new < s.m.h_next
  owned : s.o new = some p
  zero : ∀ i : u32, i < 256 → s.m.mem.read_u32 (new + i * 4) = 0
  before : node M0 p (vnode v) = none
  mapped : node s.m p (vnode v) = some new
  same : ∀ k i j, (Node.heap k i j).Valid → Node.heap k i j ≠ vnode v →
    node s.m p (.heap k i j) = node M0 p (.heap k i j)

def Post (p : u32) (M0 : Machine) (v : u32) (s : St) : Prop := ∃ new, Post' p M0 v new s

/-- Ghost postcondition of `alloc`, when an assertion fails. -/
structure ErrPost (p : u32) (M0 : Machine) (e : Err) (s : St) : Prop where
  l : L p s
  same : ∀ k i j, (Node.heap k i j).Valid → node s.m p (.heap k i j) = node M0 p (.heap k i j)
  reason : match e with
    | .heapOOM => 0 - 1024 ≤ s.m.h_next
    | .metaOOM => h_start ≤ s.m.m_next
    | .tableFull => ∀ k i j, (Node.heap k i j).Valid → node s.m p (.heap k i j) ≠ none
    | _ => False

theorem Post.frame {p M0 v s s'} (hp : p < 4) (h : Post p M0 v s) (f : Frame p s s') :
    Post p M0 v s' := by
  obtain ⟨new, h⟩ := h
  have x := f.ext
  exact ⟨new, h.l.ext hp x, h.v_aligned, h.aligned, h.lo, h.since, lt_of_lt_of_le' h.hi x.h_mono,
    x.owner _ h.owned,
    fun i hi => ((x.own _ (own_page hi h.aligned h.owned)).2).trans (h.zero i hi), h.before,
    (x.node hp h.l _ (vnode_valid v)).trans h.mapped,
    fun k i j hv hne => (x.node hp h.l _ hv).trans (h.same k i j hv hne)⟩

theorem ErrPost.frame {p M0 e s s'} (hp : p < 4) (h : ErrPost p M0 e s) (f : Frame p s s') :
    ErrPost p M0 e s' := by
  have x := f.ext
  refine ⟨h.l.ext hp x, fun k i j hv => (x.node hp h.l _ hv).trans (h.same k i j hv), ?_⟩
  have r := h.reason
  cases e with
  | heapOOM => exact BitVec.le_trans r f.h_mono
  | metaOOM => exact BitVec.le_trans r f.m_mono
  | tableFull => intro k i j hv; rw [x.node hp h.l _ hv]; exact r k i j hv
  | _ => exact r

theorem Ext.slot {p s s'} (hp : p < 4) (hL : L p s) (h : Ext p s s') {nd : Node}
    (hv : nd.Valid) : slot s'.m p nd = slot s.m p nd := by
  cases nd with
  | mid k => rfl
  | leaf k i => simp only [Mmu.slot]; rw [h.node hp hL (.mid k) hv.1]
  | heap k i j => simp only [Mmu.slot]; rw [h.node hp hL (.leaf k i) ⟨hv.1, hv.2.1⟩]

/-- The fresh page stays zeroed when a table entry is written. -/
theorem zero_write {p s new nd x v} (hp : p < 4) (hJ : J s) (hL : L p s) (hF : Fresh p new s)
    (hv : nd.Valid) (hs : slot s.m p nd = some x) (i : u32) (hi : i < 256) :
    (s.write x v).m.mem.read_u32 (new + i * 4) = 0 := by
  rw [Mem.read_write_ne _ _ _ _ (slot_own hp hL hv hs).1 (own_page hi hF.aligned hF.owned).1
    (slot_ne_unlinked hp hJ hF.aligned hF.owned hF.unlinked hv hs hi).symm]
  exact hF.zero i hi

section
variable {R G : St → St → Prop} {p : u32} {β : Type}

/-- Reading a directory entry and allocating the next-level table if it is absent: the common
pattern of the two outer loops. -/
theorem wp_entry (hp : p < 4) (hR : ∀ s s', R s s' → Rely p s s')
    (hG : ∀ s s', Guar p s s' → G s s') {am : Prog u32} (ham : MetaSpec R G p am)
    {M0 : Machine} {new x : u32} {nd : Node} (hv : nd.Valid) (hnh : ∀ k i j, nd ≠ .heap k i j)
    (hK : ∀ a, 1024 ≤ a → a < h_start → Kind nd a)
    {F : u32 → Prog β} {Q : β → St → Prop} {E : Err → St → Prop} {s : St}
    (B : Base p M0 new s) (hs : slot s.m p nd = some x)
    (hF : ∀ a s', Base p M0 new s' →
      (∀ nd' : Node, nd'.Valid → nd' ≠ nd → node s'.m p nd' = node s.m p nd') →
      node s'.m p nd = some a → wp R G p (F a) Q E s')
    (hE : ∀ s', Base p M0 new s' → h_start ≤ s'.m.m_next → E .metaOOM s') :
    wp R G p (read_u32 x >>= fun t =>
      if t % 2 = 0 then am >>= fun a => write_u32 x (a ||| 1) >>= fun _ => pure a >>= F
      else pure ((t >>> 10) <<< 10) >>= F) Q E s := by
  refine wp_bind (wp_read hR hG (slot_own hp B.l hv hs) fun s1 h1 _ _ => ?_)
  have hn : node s.m p nd = ent (s.m.mem.read_u32 x) := by rw [node_eq_slot, hs]; rfl
  have x1 := (hR _ _ h1).toFrame.ext
  have B1 := B.ext hp x1
  split
  · rename_i h0
    simp only [ent, h0, ite_true] at hn
    refine wp_bind (ham _ _ s1 B1.l (fun a s2 x2 l2 hFa hna lo hi => ?_)
      (fun s2 x2 _ h => hE s2 (B1.ext hp x2) h))
    refine wp_bind (wp_write hG fun s3 h3 J3 L3 => ?_)
    have x3 := (hR _ _ h3).toFrame.ext
    have xs := (x1.trans x2).trans x3
    have B3 := B.ext hp xs
    have hFa := hFa.ext hp l2 x3
    have hs3 := (xs.slot hp B.l hv).trans hs
    have hn3 := (xs.node hp B.l nd hv).trans hn
    have lk := link hp J3 L3 hFa hv hs3 hn3
    have Lw := L3.link hp J3 hFa hv hs3 hn3 (hK a lo hi)
    refine ⟨slot_own hp L3 hv hs3, Lw, hF a _ ⟨Lw, ?_, ?_, B.lo, B.since, B3.hi⟩ ?_ ?_⟩
    · intro k i j hvh
      exact ((lk _ hvh).2 (hnh k i j).symm).trans (B3.same k i j hvh)
    · refine ⟨B.fresh.aligned, B3.fresh.owned, zero_write hp J3 L3 B3.fresh hv hs3, ?_⟩
      intro nd' hv' e
      by_cases hc : nd' = nd
      · rw [(lk nd' hv').1 hc] at e; injection e with e; subst e
        exact hna B1.fresh.owned
      · rw [(lk nd' hv').2 hc] at e; exact B3.fresh.unlinked nd' hv' e
    · intro nd' hv' hc
      exact ((lk nd' hv').2 hc).trans (xs.node hp B.l nd' hv')
    · exact (lk nd hv).1 rfl
  · rename_i h0
    simp only [ent, h0, ite_false] at hn
    exact hF _ s1 B1 (fun nd' hv' _ => x1.node hp B.l nd' hv') ((x1.node hp B.l nd hv).trans hn)

/-- All slots before `(k, i, j)` in lexicographic order are taken. -/
def Done (p : u32) (M0 : Machine) (k i j : Nat) : Prop :=
  ∀ k' i' j' : u32, (Node.heap k' i' j').Valid →
    (k'.toNat < k ∨ k'.toNat = k ∧ (i'.toNat < i ∨ i'.toNat = i ∧ j'.toNat < j)) →
    node M0 p (.heap k' i' j') ≠ none

theorem vnode_vaddr {k i j : u32} (hk : k < 64) (hi : i < 256) (hj : j < 256) :
    vnode (k <<< 26 ||| i <<< 18 ||| j <<< 10) = .heap k i j := by
  unfold vnode; congr 1 <;> bv_decide

theorem vaddr_aligned (k i j : u32) : (k <<< 26 ||| i <<< 18 ||| j <<< 10) % 1024 = 0 := by
  bv_decide

theorem ofNat_lt {i : Nat} {n : u32} (h : i < n.toNat) : BitVec.ofNat 32 i < n := by
  have := n.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h

theorem allocWith_spec (hp : p < 4) (hR : ∀ s s', R s s' → Rely p s s')
    (hG : ∀ s s', Guar p s s' → G s s') {am ah : Prog u32}
    (ham : MetaSpec R G p am) (hah : HeapSpec R G p ah) {s : St} (hL : L p s) :
    wp R G p (allocWith am ah p) (Post p s.m) (ErrPost p s.m) s := by
  generalize hM0 : s.m = M0
  unfold allocWith
  refine wp_bind (wp_require (fun _ => ?_) (fun h => absurd ⟨by bv_decide, by bv_decide⟩ h))
  refine wp_bind (hah _ _ s hL (fun new s1 x1 L1 F1 lo since hi => ?_) (fun s1 x1 L1 h => ?_))
  case refine_2 =>
    exact ⟨L1, fun k i j hv => by rw [x1.node hp hL _ hv, hM0], h⟩
  have B1 : Base p M0 new s1 :=
    ⟨L1, fun k i j hv => by rw [x1.node hp hL _ hv, hM0], F1, lo, by rw [← hM0]; exact since, hi⟩
  clear hM0 hL x1 since
  have hE : ∀ s', Base p M0 new s' → h_start ≤ s'.m.m_next → ErrPost p M0 .metaOOM s' :=
    fun s' B h => ⟨B.l, B.same, h⟩
  refine wp_bind (wp_range (fun k s => Base p M0 new s ∧ Done p M0 k 0 0)
    ⟨B1, fun _ _ _ _ h => by omega⟩ ?_ ?_)
  case refine_2 =>
    rintro s ⟨B, D⟩
    refine ⟨B.l, B.same, fun k i j hv => ?_⟩
    rw [B.same k i j hv]
    exact D k i j hv (.inl hv.1)
  -- top level
  rintro kn hkn s2 ⟨B2, D2⟩
  have hk : BitVec.ofNat 32 kn < 64 := ofNat_lt hkn
  have ek : (BitVec.ofNat 32 kn).toNat = kn := by rw [BitVec.toNat_ofNat]; omega
  refine wp_entry hp hR hG ham (nd := .mid (BitVec.ofNat 32 kn)) hk nofun (fun _ h h' => ⟨h, h'⟩)
    B2 rfl (fun mid s3 B3 _ hmid => ?_) hE
  refine wp_bind (wp_range (fun i s => Base p M0 new s ∧
    node s.m p (.mid (BitVec.ofNat 32 kn)) = some mid ∧ Done p M0 kn i 0)
    ⟨B3, hmid, D2⟩ ?_ ?_)
  case refine_2 =>
    rintro s ⟨B, _, D⟩
    refine ⟨rfl, B, fun k' i' j' hv h => D k' i' j' hv ?_⟩
    have : i'.toNat < 256 := hv.2.1
    omega
  -- mid level
  clear B3 hmid
  rintro i hin s4 ⟨B4, hmid, D4⟩
  have hi : BitVec.ofNat 32 i < 256 := ofNat_lt hin
  have ei : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  refine wp_entry hp hR hG ham (nd := .leaf (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i)) ⟨hk, hi⟩
    nofun (fun _ h h' => ⟨h, h'⟩) B4 (by simp only [slot]; rw [hmid]; rfl)
    (fun leaf s5 B5 keep hleaf => ?_) hE
  have hmid5 := (keep (.mid (BitVec.ofNat 32 kn)) hk nofun).trans hmid
  refine wp_bind (wp_range (fun j s => Base p M0 new s ∧
    node s.m p (.mid (BitVec.ofNat 32 kn)) = some mid ∧
    node s.m p (.leaf (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i)) = some leaf ∧ Done p M0 kn i j)
    ⟨B5, hmid5, hleaf, D4⟩ ?_ ?_)
  case refine_2 =>
    rintro s ⟨B, hm, _, D⟩
    refine ⟨rfl, B, hm, fun k' i' j' hv h => D k' i' j' hv ?_⟩
    have : j'.toNat < 256 := hv.2.2
    omega
  -- leaf level
  clear B5 hleaf keep hmid5
  rintro j hjn s6 ⟨B6, hmid, hleaf, D6⟩
  have hj : BitVec.ofNat 32 j < 256 := ofNat_lt hjn
  have ej : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  have hv : (Node.heap (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i) (BitVec.ofNat 32 j)).Valid :=
    ⟨hk, hi, hj⟩
  have hvl : (Node.leaf (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i)).Valid := ⟨hk, hi⟩
  have hs : slot s6.m p (.heap (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i) (BitVec.ofNat 32 j)) =
      some (leaf + BitVec.ofNat 32 j * 4) := by simp only [slot]; rw [hleaf]; rfl
  have hn := node_eq_slot s6.m p (.heap (BitVec.ofNat 32 kn) (BitVec.ofNat 32 i) (BitVec.ofNat 32 j))
  rw [hs, Option.bind_some] at hn
  refine wp_bind (wp_read hR hG (slot_own hp B6.l hv hs) fun s7 h7 _ _ => ?_)
  have x7 := (hR _ _ h7).toFrame.ext
  split
  · -- free slot: install the new page
    rename_i h0
    simp only [ent, h0, ite_true] at hn
    refine wp_bind (wp_write hG fun s8 h8 J8 L8 => ?_)
    have x8 := x7.trans (hR _ _ h8).toFrame.ext
    have B8 := B6.ext hp x8
    have hs8 := (x8.slot hp B6.l hv).trans hs
    have hn8 := (x8.node hp B6.l _ hv).trans hn
    have lk := link hp J8 L8 B8.fresh hv hs8 hn8
    have Lw := L8.link hp J8 B8.fresh hv hs8 hn8 B8.lo
    have ev := vnode_vaddr hk hi hj
    refine ⟨slot_own hp L8 hv hs8, Lw, new, Lw, vaddr_aligned _ _ _, B8.fresh.aligned, B8.lo,
      B8.since, B8.hi, B8.fresh.owned, zero_write hp J8 L8 B8.fresh hv hs8, ?_, ?_, ?_⟩
    · rw [ev, ← B6.same _ _ _ hv]; exact hn
    · rw [ev]; exact (lk _ hv).1 rfl
    · intro k' i' j' hv' hne
      rw [ev] at hne
      exact ((lk _ hv').2 hne).trans (B8.same _ _ _ hv')
  · rename_i h0
    simp only [ent, h0, ite_false] at hn
    refine ⟨rfl, B6.ext hp x7, (x7.node hp B6.l (.mid (BitVec.ofNat 32 kn)) hk).trans hmid,
      (x7.node hp B6.l _ hvl).trans hleaf, fun k' i' j' hv' h => ?_⟩
    by_cases hc : k'.toNat = kn ∧ i'.toNat = i ∧ j'.toNat = j
    · obtain ⟨h1, h2, h3⟩ := hc
      have e1 : k' = BitVec.ofNat 32 kn := BitVec.eq_of_toNat_eq (h1.trans ek.symm)
      have e2 : i' = BitVec.ofNat 32 i := BitVec.eq_of_toNat_eq (h2.trans ei.symm)
      have e3 : j' = BitVec.ofNat 32 j := BitVec.eq_of_toNat_eq (h3.trans ej.symm)
      subst e1 e2 e3
      rw [← B6.same _ _ _ hv', hn]; nofun
    · exact D6 k' i' j' hv' (by omega)

end
end Mmu
