import Mmu.Logic

/-! # Correctness of the page allocators of Listings 2 and 6 -/

namespace Mmu

section Specs
variable (R G : St → St → Prop) (p : u32)

/-- Specification shared by both versions of `alloc_meta_page`: existing tables are untouched
and the result is a fresh page of the metadata region. -/
def MetaSpec (x : Prog u32) : Prop := ∀ (Q : u32 → St → Prop) (E : Err → St → Prop) (s : St), L p s →
  (∀ a s', Ext p s s' → L p s' → Fresh p a s' → s.o a ≠ some p → 1024 ≤ a → a < h_start → Q a s') →
  (∀ s', Ext p s s' → L p s' → h_start ≤ s'.m.m_next → E .metaOOM s') →
  wp R G p x Q E s

/-- Specification shared by both versions of `alloc_heap_page`. -/
def HeapSpec (x : Prog u32) : Prop := ∀ (Q : u32 → St → Prop) (E : Err → St → Prop) (s : St), L p s →
  (∀ a s', Ext p s s' → L p s' → Fresh p a s' → h_start ≤ a → s.m.h_next ≤ a →
    a < s'.m.h_next → Q a s') →
  (∀ s', Ext p s s' → L p s' → 0 - 1024 ≤ s'.m.h_next → E .heapOOM s') →
  wp R G p x Q E s
end Specs

variable {R G : St → St → Prop} {p : u32}

theorem zero_spec (hp : p < 4) (hR : ∀ s s', R s s' → Rely p s s')
    (hG : ∀ s s', Guar p s s' → G s s') {a : u32} (al : a % 1024 = 0) {s0 s : St}
    {Q : Unit → St → Prop} {E : Err → St → Prop}
    (hL0 : L p s0) (h0 : s0.o a ≠ some p) (hx : Ext p s0 s) (ho : s.o a = some p)
    (h : ∀ s', Ext p s0 s' → L p s' → Fresh p a s' → s.m.h_next ≤ s'.m.h_next → Q () s') :
    wp R G p (zero_page_out a) Q E s := by
  unfold zero_page_out
  refine wp_bind (wp_require (fun _ => ?_) (fun h => absurd al h))
  refine wp_bind (wp_range (fun i t => Ext p s0 t ∧ t.o a = some p ∧ s.m.h_next ≤ t.m.h_next ∧
    ∀ j : u32, j < 256 → j.toNat < i → t.m.mem.read_u32 (a + j * 4) = 0)
    ⟨hx, ho, BitVec.le_refl _, by intros; omega⟩ ?_ ?_)
  · rintro i hi t ⟨hx, ho, hm, hz⟩
    refine wp_bind (wp_write hG fun s' hs hJ hL => ?_)
    have hr := (hR _ _ hs).toFrame.ext
    have ho' := hr.owner a ho
    have hi' : BitVec.ofNat 32 i < 256 := by
      show (BitVec.ofNat 32 i).toNat < 256
      rw [BitVec.toNat_ofNat]; omega
    have hown := own_page hi' al ho'
    have hx' : Ext p s0 (s'.write (a + BitVec.ofNat 32 i * 4) 0) := by
      have hx1 := hx.trans hr
      refine ⟨fun b hb => ⟨(hx1.own b hb).1, ?_⟩, hx1.owner, hx1.h_mono⟩
      rw [← (hx1.own b hb).2]
      refine Mem.read_write_ne _ _ _ _ hown.1 hb.1 ?_
      rintro rfl
      rcases hb.2 with hb | hb
      · exact h0 (by rwa [show pg (a + BitVec.ofNat 32 i * 4) = a by bv_decide] at hb)
      · have := (hJ.owned _ _ ho').2
        bv_decide
    refine ⟨hown, hL0.ext hp hx', rfl, hx', ho', BitVec.le_trans hm hr.h_mono, ?_⟩
    intro j hj hji
    by_cases hc : j = BitVec.ofNat 32 i
    · subst hc; exact Mem.read_write_same _ _ _
    · have hj' := own_page hj al ho'
      show Mem.read_u32 (Mem.write_u32 _ _ _) _ = _
      rw [Mem.read_write_ne _ _ _ _ hown.1 hj'.1 (by bv_decide), (hr.own _ (own_page hj al ho)).2]
      refine hz j hj ?_
      have : j.toNat ≠ i := by
        intro h; apply hc; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      omega
  · rintro t ⟨hx, ho, hm, hz⟩
    have hL := hL0.ext hp hx
    refine h t hx hL ⟨al, ho, fun i hi => hz i hi (by simpa [BitVec.lt_def] using hi), ?_⟩ hm
    intro nd hv hn
    rw [hx.node hp hL0 nd hv] at hn
    exact h0 (hL0.owned nd a hv hn).1

/-- Ghost update: give the page at `a` to `p`. -/
def give (o : u32 → Option u32) (a p : u32) : u32 → Option u32 :=
  fun b => if b = a then some p else o b

theorem give_own {s : St} {m' : Machine} {a q : u32} (hn : s.o a = none)
    {b : u32} (h : Own s q b) : Own ⟨m', give s.o a p⟩ q b := by
  refine ⟨h.1, h.2.imp_left fun h => ?_⟩
  have : pg b ≠ a := by intro e; rw [e, hn] at h; cases h
  simp only [give, this, ite_false]; exact h

/-- Bumping a pointer preserves the well-formedness, what others own, and what `p` owned. -/
theorem give_frame {s : St} {m' : Machine} {a : u32} (hn : s.o a = none)
    (hmem : m'.mem = s.m.mem) (hm : s.m.m_next ≤ m'.m_next) (hh : s.m.h_next ≤ m'.h_next) :
    (∀ q, q ≠ p → Frame q s ⟨m', give s.o a p⟩) ∧ Ext p s ⟨m', give s.o a p⟩ := by
  constructor
  · intro q hq
    refine ⟨fun b hb => ⟨give_own hn hb, by rw [hmem]⟩, fun b => ?_, hm, hh⟩
    simp only [give]; split
    · subst_vars; rw [hn]; simp [Ne.symm hq]
    · exact Iff.rfl
  · refine ⟨fun b hb => ⟨give_own hn hb, by rw [hmem]⟩, fun b hb => ?_, hh⟩
    have : b ≠ a := by intro e; rw [e, hn] at hb; cases hb
    simp only [give, this, ite_false]; exact hb

theorem J.m_free {s} (h : J s) (hlt : s.m.m_next < h_start) : s.o s.m.m_next = none := by
  cases e : s.o s.m.m_next with
  | none => rfl
  | some q =>
    have := (h.owned _ _ e).2
    have := h.h_lower
    bv_decide

theorem J.h_free {s} (h : J s) : s.o s.m.h_next = none := by
  cases e : s.o s.m.h_next with
  | none => rfl
  | some q =>
    have := (h.owned _ _ e).2
    have := h.h_lower; have := h.m_upper
    bv_decide

theorem J.bump_m {s} (h : J s) (hlt : s.m.m_next < h_start) :
    J ⟨{ s.m with m_next := s.m.m_next + 1024 }, give s.o s.m.m_next p⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, h4, h5, ?_⟩
  · show (s.m.m_next + 1024) % 1024 = 0; bv_decide
  · show 1024 ≤ s.m.m_next + 1024; bv_decide
  · show s.m.m_next + 1024 ≤ h_start; bv_decide
  · intro b q hb
    show b % 1024 = 0 ∧ ((1024 ≤ b ∧ b < s.m.m_next + 1024) ∨ (h_start ≤ b ∧ b < s.m.h_next))
    simp only [give] at hb; split at hb
    · subst_vars; exact ⟨h1, .inl ⟨h2, by bv_decide⟩⟩
    · have := h6 b q hb
      exact ⟨this.1, this.2.imp_left fun h => ⟨h.1, by bv_decide⟩⟩

theorem J.bump_h {s} (h : J s) (hlt : s.m.h_next < 0 - 1024) :
    J ⟨{ s.m with h_next := s.m.h_next + 1024 }, give s.o s.m.h_next p⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · show (s.m.h_next + 1024) % 1024 = 0; bv_decide
  · show h_start ≤ s.m.h_next + 1024; bv_decide
  · intro b q hb
    show b % 1024 = 0 ∧ ((1024 ≤ b ∧ b < s.m.m_next) ∨ (h_start ≤ b ∧ b < s.m.h_next + 1024))
    simp only [give] at hb; split at hb
    · subst_vars; exact ⟨h4, .inr ⟨h5, by bv_decide⟩⟩
    · have := h6 b q hb
      exact ⟨this.1, this.2.imp_right fun h => ⟨h.1, by bv_decide⟩⟩

theorem bump_m_le {m : u32} (h : m < h_start) : m ≤ m + 1024 := by bv_decide
theorem bump_h_lt {m : u32} (h : m < 0 - 1024) : m < m + 1024 := by bv_decide
theorem lt_of_lt_of_le' {a b c : u32} (h : a < b) (g : b ≤ c) : a < c := by bv_decide
theorem not_lt_le {a b : u32} (h : ¬a < b) : b ≤ a := by bv_decide

/-! ## Rules for the operations on the allocator state -/

theorem wp_get_m (hG : ∀ s s', Guar p s s' → G s s') {Q : u32 → St → Prop} {E s}
    (h : ∀ s', R s s' → J s' → L p s' → Q s'.m.m_next s') : wp R G p get_m_next Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨s'.o, hJ, hL, hG _ _ (Guar.refl _ _), h s' hs hJ hL⟩

theorem wp_get_h (hG : ∀ s s', Guar p s s' → G s s') {Q : u32 → St → Prop} {E s}
    (h : ∀ s', R s s' → J s' → L p s' → Q s'.m.h_next s') : wp R G p get_h_next Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨s'.o, hJ, hL, hG _ _ (Guar.refl _ _), h s' hs hJ hL⟩

/-- `m_next += 1024`, where `v` was read earlier and is known to be still current. -/
theorem wp_bump_m (hp : p < 4) {v : u32} {Q : Unit → St → Prop} {E s}
    (hv : ∀ s', R s s' → v = s'.m.m_next ∧ s'.m.m_next < h_start)
    (hG : ∀ s' o', R s s' → SeqGuar p s' ⟨{ s'.m with m_next := v + 1024 }, o'⟩ →
      G s' ⟨{ s'.m with m_next := v + 1024 }, o'⟩)
    (h : ∀ s' s'', R s s' → J s' → L p s' → Ext p s' s'' → s'.o v ≠ some p → s''.o v = some p →
      s''.m = { s'.m with m_next := v + 1024 } → 1024 ≤ v → v % 1024 = 0 → Q () s'') :
    wp R G p (set_m_next (v + 1024)) Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨rfl, hlt⟩ := hv s' hs
  have hn := hJ.m_free hlt
  have hJ' := hJ.bump_m (p := p) hlt
  have ⟨hg, hx⟩ := give_frame (p := p) (m' := { s'.m with m_next := s'.m.m_next + 1024 }) hn rfl
    (bump_m_le hlt) (BitVec.le_refl _)
  exact ⟨_, hJ', hL.ext hp hx, hG _ _ hs hg, h s' _ hs hJ hL hx (by rw [hn]; nofun)
    (by simp [give]) rfl hJ.m_lower hJ.m_aligned⟩

theorem wp_bump_h (hp : p < 4) {v : u32} {Q : Unit → St → Prop} {E s}
    (hv : ∀ s', R s s' → v = s'.m.h_next ∧ s'.m.h_next < 0 - 1024)
    (hG : ∀ s' o', R s s' → SeqGuar p s' ⟨{ s'.m with h_next := v + 1024 }, o'⟩ →
      G s' ⟨{ s'.m with h_next := v + 1024 }, o'⟩)
    (h : ∀ s' s'', R s s' → J s' → L p s' → Ext p s' s'' → s'.o v ≠ some p → s''.o v = some p →
      s''.m = { s'.m with h_next := v + 1024 } → h_start ≤ v → v % 1024 = 0 → Q () s'') :
    wp R G p (set_h_next (v + 1024)) Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨rfl, hlt⟩ := hv s' hs
  have hn := hJ.h_free
  have hJ' := hJ.bump_h (p := p) hlt
  have ⟨hg, hx⟩ := give_frame (p := p) (m' := { s'.m with h_next := s'.m.h_next + 1024 }) hn rfl
    (BitVec.le_refl _) (BitVec.le_of_lt (bump_h_lt hlt))
  exact ⟨_, hJ', hL.ext hp hx, hG _ _ hs hg, h s' _ hs hJ hL hx (by rw [hn]; nofun)
    (by simp [give]) rfl hJ.h_lower hJ.h_aligned⟩

/-! ## Listing 2 (sequential: no interference) -/

theorem seqR : ∀ s s' : St, s = s' → Rely p s s' := by rintro s _ rfl; exact Rely.refl _ _
theorem seqG : ∀ s s' : St, Guar p s s' → SeqGuar p s s' := fun _ _ h q hq => (h q hq).toFrame

theorem alloc_meta_page_spec (hp : p < 4) : MetaSpec Eq (SeqGuar p) p alloc_meta_page := by
  intro Q E s hL hQ hE
  unfold alloc_meta_page
  refine wp_bind (wp_get_m seqG ?_); rintro _ rfl hJ _
  refine wp_bind (wp_require (fun hlt => ?_) (fun hge => hE s (Ext.refl _ _) hL (not_lt_le hge)))
  refine wp_bind (wp_get_m seqG ?_); rintro _ rfl _ _
  refine wp_bind (wp_get_m seqG ?_); rintro _ rfl _ _
  refine wp_bind (wp_bump_m hp (by rintro _ rfl; exact ⟨rfl, hlt⟩) (fun _ _ _ h => h) ?_)
  rintro _ s2 rfl _ _ hx hn ho _ hlo al
  refine wp_bind (zero_spec hp seqR seqG al hL hn hx ho fun s3 hx3 hL3 hF _ => ?_)
  exact hQ _ s3 hx3 hL3 hF hn hlo hlt

theorem alloc_heap_page_spec (hp : p < 4) : HeapSpec Eq (SeqGuar p) p alloc_heap_page := by
  intro Q E s hL hQ hE
  unfold alloc_heap_page
  refine wp_bind (wp_get_h seqG ?_); rintro _ rfl hJ _
  refine wp_bind (wp_require (fun hlt => ?_) (fun hge => hE s (Ext.refl _ _) hL (not_lt_le hge)))
  refine wp_bind (wp_get_h seqG ?_); rintro _ rfl _ _
  refine wp_bind (wp_get_h seqG ?_); rintro _ rfl _ _
  refine wp_bind (wp_bump_h hp (by rintro _ rfl; exact ⟨rfl, hlt⟩) (fun _ _ _ h => h) ?_)
  rintro _ s2 rfl _ _ hx hn ho hm hlo al
  refine wp_bind (zero_spec hp seqR seqG al hL hn hx ho fun s3 hx3 hL3 hF hm3 => ?_)
  refine hQ _ s3 hx3 hL3 hF hlo (BitVec.le_refl _) (lt_of_lt_of_le' (bump_h_lt hlt) ?_)
  rw [hm] at hm3; exact hm3

/-! ## Listing 6 (concurrent: the locks keep the bump pointers stable) -/

/-- `Ext` does not look at the locks or at `m_next`. -/
theorem Ext.congr {s s' t : St} (h : Ext p s s') (hm : t.m.mem = s'.m.mem)
    (hh : t.m.h_next = s'.m.h_next) (ho : t.o = s'.o) : Ext p s t :=
  ⟨fun a ha => ⟨⟨(h.own a ha).1.1, by rw [ho]; exact (h.own a ha).1.2⟩,
    by rw [hm]; exact (h.own a ha).2⟩, by rw [ho]; exact h.owner, by rw [hh]; exact h.h_mono⟩

theorem wp_acquire_m (hp : p < 4) {Q : Unit → St → Prop} {E s}
    (h : ∀ s', R s s' → L p s' → Q () ⟨{ s'.m with m_lock := some p }, s'.o⟩)
    (hG : ∀ s s', Guar p s s' → G s s') : wp R G p m_lock_acquire Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec] at he
  split at he
  · rename_i hf
    injection he with he; injection he with _ he; subst he
    refine ⟨s'.o, ⟨hJ.1, hJ.2, hJ.3, hJ.4, hJ.5, hJ.6⟩, hL.ext hp ((Ext.refl _ _).congr rfl rfl rfl), hG _ _ fun q _ => ?_, h s' hs hL⟩
    exact ⟨⟨fun _ hb => ⟨hb, rfl⟩, fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩,
      fun e => (by rw [hf] at e; cases e), fun e => ⟨e, rfl⟩⟩
  · cases he

theorem wp_acquire_h (hp : p < 4) {Q : Unit → St → Prop} {E s}
    (h : ∀ s', R s s' → L p s' → Q () ⟨{ s'.m with h_lock := some p }, s'.o⟩)
    (hG : ∀ s s', Guar p s s' → G s s') : wp R G p h_lock_acquire Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec] at he
  split at he
  · rename_i hf
    injection he with he; injection he with _ he; subst he
    refine ⟨s'.o, ⟨hJ.1, hJ.2, hJ.3, hJ.4, hJ.5, hJ.6⟩, hL.ext hp ((Ext.refl _ _).congr rfl rfl rfl), hG _ _ fun q _ => ?_, h s' hs hL⟩
    exact ⟨⟨fun _ hb => ⟨hb, rfl⟩, fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩,
      fun e => ⟨e, rfl⟩, fun e => (by rw [hf] at e; cases e)⟩
  · cases he

theorem wp_release_m (hp : p < 4) {Q : Unit → St → Prop} {E s} (hl : ∀ s', R s s' → s'.m.m_lock = some p)
    (h : ∀ s', R s s' → L p s' → Q () ⟨{ s'.m with m_lock := none }, s'.o⟩)
    (hG : ∀ s s', Guar p s s' → G s s') : wp R G p m_lock_release Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  refine ⟨s'.o, ⟨hJ.1, hJ.2, hJ.3, hJ.4, hJ.5, hJ.6⟩, hL.ext hp ((Ext.refl _ _).congr rfl rfl rfl), hG _ _ fun q hq => ?_, h s' hs hL⟩
  exact ⟨⟨fun _ hb => ⟨hb, rfl⟩, fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩,
    fun e => (by rw [hl s' hs] at e; injection e with e; exact absurd e.symm hq), fun e => ⟨e, rfl⟩⟩

theorem wp_release_h (hp : p < 4) {Q : Unit → St → Prop} {E s} (hl : ∀ s', R s s' → s'.m.h_lock = some p)
    (h : ∀ s', R s s' → L p s' → Q () ⟨{ s'.m with h_lock := none }, s'.o⟩)
    (hG : ∀ s s', Guar p s s' → G s s') : wp R G p h_lock_release Q E s := by
  intro s' hs hJ hL r m' he
  simp only [Op.exec, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  refine ⟨s'.o, ⟨hJ.1, hJ.2, hJ.3, hJ.4, hJ.5, hJ.6⟩, hL.ext hp ((Ext.refl _ _).congr rfl rfl rfl), hG _ _ fun q hq => ?_, h s' hs hL⟩
  exact ⟨⟨fun _ hb => ⟨hb, rfl⟩, fun _ => Iff.rfl, BitVec.le_refl _, BitVec.le_refl _⟩,
    fun e => ⟨e, rfl⟩, fun e => (by rw [hl s' hs] at e; injection e with e; exact absurd e.symm hq)⟩

theorem Locked.alloc_meta_page_spec (hp : p < 4) :
    MetaSpec (Rely p) (Guar p) p Locked.alloc_meta_page := by
  intro Q E s hL hQ hE
  unfold Locked.alloc_meta_page
  refine wp_bind (wp_acquire_m hp (fun s1 h1 _ => ?_) (fun _ _ h => h))
  have x1 : Ext p s ⟨{ s1.m with m_lock := some p }, s1.o⟩ := h1.toFrame.ext.congr rfl rfl rfl
  generalize hs1' : St.mk { s1.m with m_lock := some p } s1.o = s1' at x1 ⊢
  have l1 : s1'.m.m_lock = some p := by rw [← hs1']
  refine wp_bind (wp_get_m (fun _ _ h => h) fun s2 h2 _ hL2 => ?_)
  have l2 := (h2.m_lock l1).1
  have x2 := x1.trans h2.toFrame.ext
  refine wp_bind (wp_require (fun hlt => ?_) (fun hge => hE s2 x2 hL2 (not_lt_le hge)))
  refine wp_bind (wp_get_m (fun _ _ h => h) fun s3 h3 _ _ => ?_)
  have l3 := h3.m_lock l2
  have x3 := x2.trans h3.toFrame.ext
  refine wp_bind (wp_get_m (fun _ _ h => h) fun s4 h4 _ _ => ?_)
  have l4 := h4.m_lock l3.1
  have x4 := x3.trans h4.toFrame.ext
  rw [l4.2]
  have hlt3 : s3.m.m_next < h_start := by rw [l3.2]; exact hlt
  refine wp_bind (wp_bump_m hp (fun s' h => ?_) (fun s' o' h hg q hq => ?_) ?_)
  · have l := (h.m_lock l4.1).2.trans l4.2
    exact ⟨l.symm, by rw [l]; exact hlt3⟩
  · refine ⟨hg q hq, fun e => ?_, fun e => ⟨e, rfl⟩⟩
    rw [(h.m_lock l4.1).1] at e; injection e with e; exact absurd e.symm hq
  intro s5 s6 h5 _ _ x56 hn ho hm hlo al
  have x5 := x4.trans h5.toFrame.ext
  have l6 : s6.m.m_lock = some p := by rw [hm]; exact (h5.m_lock l4.1).1
  refine wp_bind (wp_release_m hp (fun s' h => (h.m_lock l6).1) (fun s7 h7 _ => ?_) (fun _ _ h => h))
  have x7 : Ext p s5 ⟨{ s7.m with m_lock := none }, s7.o⟩ :=
    (x56.trans h7.toFrame.ext).congr rfl rfl rfl
  have hL5 := hL.ext hp x5
  refine wp_bind (zero_spec hp (fun _ _ h => h) (fun _ _ h => h) al hL5 hn x7
    (h7.toFrame.ext.owner _ ho) fun s8 x8 hL8 hF _ => ?_)
  exact hQ _ s8 (x5.trans x8) hL8 hF (fun e => hn (x5.owner _ e)) hlo hlt3

theorem Locked.alloc_heap_page_spec (hp : p < 4) :
    HeapSpec (Rely p) (Guar p) p Locked.alloc_heap_page := by
  intro Q E s hL hQ hE
  unfold Locked.alloc_heap_page
  refine wp_bind (wp_acquire_h hp (fun s1 h1 _ => ?_) (fun _ _ h => h))
  have x1 : Ext p s ⟨{ s1.m with h_lock := some p }, s1.o⟩ := h1.toFrame.ext.congr rfl rfl rfl
  generalize hs1' : St.mk { s1.m with h_lock := some p } s1.o = s1' at x1 ⊢
  have l1 : s1'.m.h_lock = some p := by rw [← hs1']
  refine wp_bind (wp_get_h (fun _ _ h => h) fun s2 h2 _ hL2 => ?_)
  have l2 := (h2.h_lock l1).1
  have x2 := x1.trans h2.toFrame.ext
  refine wp_bind (wp_require (fun hlt => ?_) (fun hge => hE s2 x2 hL2 (not_lt_le hge)))
  refine wp_bind (wp_get_h (fun _ _ h => h) fun s3 h3 _ _ => ?_)
  have l3 := h3.h_lock l2
  have x3 := x2.trans h3.toFrame.ext
  refine wp_bind (wp_get_h (fun _ _ h => h) fun s4 h4 _ _ => ?_)
  have l4 := h4.h_lock l3.1
  have x4 := x3.trans h4.toFrame.ext
  rw [l4.2]
  have hlt3 : s3.m.h_next < 0 - 1024 := by rw [l3.2]; exact hlt
  refine wp_bind (wp_bump_h hp (fun s' h => ?_) (fun s' o' h hg q hq => ?_) ?_)
  · have l := (h.h_lock l4.1).2.trans l4.2
    exact ⟨l.symm, by rw [l]; exact hlt3⟩
  · refine ⟨hg q hq, fun e => ⟨e, rfl⟩, fun e => ?_⟩
    rw [(h.h_lock l4.1).1] at e; injection e with e; exact absurd e.symm hq
  intro s5 s6 h5 _ _ x56 hn ho hm hlo al
  have x5 := x4.trans h5.toFrame.ext
  have l6 : s6.m.h_lock = some p := by rw [hm]; exact (h5.h_lock l4.1).1
  refine wp_bind (wp_release_h hp (fun s' h => (h.h_lock l6).1) (fun s7 h7 _ => ?_) (fun _ _ h => h))
  have x7 : Ext p s5 ⟨{ s7.m with h_lock := none }, s7.o⟩ :=
    (x56.trans h7.toFrame.ext).congr rfl rfl rfl
  have hL5 := hL.ext hp x5
  refine wp_bind (zero_spec hp (fun _ _ h => h) (fun _ _ h => h) al hL5 hn x7
    (h7.toFrame.ext.owner _ ho) fun s8 x8 hL8 hF hm8 => ?_)
  refine hQ _ s8 (x5.trans x8) hL8 hF hlo x3.h_mono
    (lt_of_lt_of_le' (bump_h_lt hlt3) (BitVec.le_trans ?_ (BitVec.le_trans h7.h_mono hm8)))
  rw [hm]; exact BitVec.le_refl _

end Mmu
