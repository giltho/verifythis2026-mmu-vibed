import Mmu.Alloc

/-! # User-facing specification of `alloc`, free of ghost state -/

namespace Mmu

/-- What holds in machine `M` after process `p` got `v` from an `alloc` started in machine `M0`,
on a machine with `n` processes. `a` is the physical address of the new page. -/
structure AllocPost (n p : u32) (M0 : Machine) (v a : u32) (M : Machine) : Prop where
  v_aligned : v % 1024 = 0
  a_aligned : a % 1024 = 0
  /-- the page is an allocated heap page... -/
  in_heap : h_start ≤ a ∧ a < M.h_next
  /-- ...that had not been allocated when `alloc` was called -/
  fresh : M0.h_next ≤ a
  /-- the virtual page was free -/
  unmapped : ∀ w : u32, w >>> 10 = v >>> 10 → translate M0 p w = none
  /-- the virtual page is now mapped to the new page -/
  mapped : ∀ w : u32, w >>> 10 = v >>> 10 → translate M p w = some (a + w % 1024)
  /-- nothing else changed in the address space of `p` -/
  unchanged : ∀ w : u32, w >>> 10 ≠ v >>> 10 → translate M p w = translate M0 p w
  zeroed : ∀ i : u32, i < 256 → M.mem.read_u32 (a + i * 4) = 0
  /-- only `p`, and only through this virtual page, can access the new page -/
  exclusive : ∀ q w b : u32, q < n → translate M q w = some b → b >>> 10 = a >>> 10 →
    q = p ∧ w >>> 10 = v >>> 10

/-- What holds when `alloc` fails: the address space of `p` is unchanged, and the failure is
justified. In particular failures `misaligned`, `badPid` and `deadlock` never occur. -/
structure AllocErr (p : u32) (M0 : Machine) (e : Err) (M : Machine) : Prop where
  unchanged : ∀ w : u32, translate M p w = translate M0 p w
  reason : match e with
    | .heapOOM => 0 - 1024 ≤ M.h_next
    | .metaOOM => h_start ≤ M.m_next
    | .tableFull => ∀ w : u32, (translate M p w).isSome
    | _ => False

theorem Post.spec {n p M0 v s} (hp : p < n) (hI : Inv n s.m) (h : Post p M0 v s) :
    ∃ a, AllocPost n p M0 v a s.m := by
  obtain ⟨a, h⟩ := h
  have al := h.aligned
  have hm : ∀ w : u32, w >>> 10 = v >>> 10 → translate s.m p w = some (a + w % 1024) := by
    intro w e; rw [translate_eq, vnode_congr e, h.mapped]; rfl
  refine ⟨a, h.v_aligned, al, ⟨h.lo, h.hi⟩, h.since, ?_, hm, ?_, h.zero, ?_⟩
  · intro w e; rw [translate_eq, vnode_congr e, h.before]; rfl
  · intro w e
    rw [translate_eq, translate_eq]
    exact congrArg _ (h.same _ _ _ (vnode_valid w) fun c => e (vnode_inj (v := w) c))
  · intro q w b hq hb e
    refine translate_page_inj hI hq hp hb (hm v rfl) ?_
    bv_decide

theorem ErrPost.spec {p M0 e s} (h : ErrPost p M0 e s) : AllocErr p M0 e s.m := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [translate_eq, translate_eq]; exact congrArg _ (h.same _ _ _ (vnode_valid w))
  · have r := h.reason
    cases e with
    | tableFull =>
      intro w
      rw [translate_eq, Option.isSome_map, Option.isSome_iff_ne_none]
      exact r _ _ _ (vnode_valid w)
    | _ => exact r

/-! ## The invariant versus its ghost version -/

theorem Inv.of_ghost {n : u32} {s : St} (hJ : J s) (hL : ∀ p, p < n → L p s) : Inv n s.m where
  m_aligned := hJ.m_aligned
  m_lower := hJ.m_lower
  m_upper := hJ.m_upper
  h_aligned := hJ.h_aligned
  h_lower := hJ.h_lower
  region p nd a hp hv e := by
    have ⟨ho, hK⟩ := (hL p hp).owned nd a hv e
    have hr := (hJ.owned a p ho).2
    have hu := hJ.m_upper
    cases nd <;> simp only [Kind] at hK <;> simp only [InRegion]
    all_goals
      generalize s.m.m_next = m at *
      generalize s.m.h_next = h at *
      clear e ho hL hJ
      bv_decide
  inj p p' nd nd' a hp hp' hv hv' e e' := by
    have h1 := ((hL p hp).owned nd a hv e).1
    have h2 := ((hL p' hp').owned nd' a hv' e').1
    rw [h1] at h2; injection h2 with h2; subst h2
    exact ⟨rfl, (hL p hp).inj nd nd' a hv hv' e e'⟩

open Classical in
/-- Ownership map read off the page tables. -/
noncomputable def owner (n : u32) (M : Machine) : u32 → Option u32 := fun a =>
  if h : ∃ p, p < n ∧ ∃ nd : Node, nd.Valid ∧ node M p nd = some a then some h.choose else none

theorem Inv.ghost {n M} (h : Inv n M) : J ⟨M, owner n M⟩ ∧ ∀ p, p < n → L p ⟨M, owner n M⟩ := by
  have hu := h.m_upper
  constructor
  · refine ⟨h.m_aligned, h.m_lower, h.m_upper, h.h_aligned, h.h_lower, ?_⟩
    intro a p e
    simp only [owner] at e
    split at e
    · rename_i hx
      obtain ⟨hp, nd, hv, hn⟩ := hx.choose_spec
      refine ⟨node_aligned hn, ?_⟩
      have := h.region _ _ _ hp hv hn
      cases nd with
      | heap k i j => exact .inr this
      | _ => exact .inl this
    · cases e
  · intro p hp
    refine ⟨fun nd a hv hn => ⟨?_, ?_⟩, fun nd nd' a hv hv' e e' => (h.inj p p nd nd' a hp hp hv hv' e e').2⟩
    · have hx : ∃ p, p < n ∧ ∃ nd : Node, nd.Valid ∧ node M p nd = some a := ⟨p, hp, nd, hv, hn⟩
      simp only [owner, hx, dite_true]
      obtain ⟨hp', nd', hv', hn'⟩ := hx.choose_spec
      rw [(h.inj _ _ _ _ _ hp' hp hv' hv hn' hn).1]
    · have := h.region _ _ _ hp hv hn
      cases nd with
      | heap k i j => exact this.1
      | _ => exact ⟨this.1, lt_of_lt_of_le' this.2 hu⟩

end Mmu
