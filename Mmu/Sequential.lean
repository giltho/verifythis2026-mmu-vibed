import Mmu.Spec

/-! # Sequential correctness of `alloc` (Q2, Q3.4) -/

namespace Mmu

/-- Programs that never acquire a lock (hence never block). -/
def Prog.LockFree {α} : Prog α → Prop
  | .pure _ => True
  | .fail _ => True
  | .op o k => o ≠ .acquireM ∧ o ≠ .acquireH ∧ ∀ r, (k r).LockFree

section LockFree
variable {α β : Type}

theorem Prog.LockFree.bind {x : Prog α} {f : α → Prog β} (hx : x.LockFree)
    (hf : ∀ a, (f a).LockFree) : (x >>= f).LockFree := by
  induction x with
  | pure a => exact hf a
  | fail e => trivial
  | op o k ih => exact ⟨hx.1, hx.2.1, fun r => ih r (hx.2.2 r)⟩

theorem Prog.LockFree.forIn {l : List α} {b : β} {f : α → β → Prog (ForInStep β)}
    (hf : ∀ a b, (f a b).LockFree) : (ForIn.forIn l b f).LockFree := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih =>
    rw [List.forIn_cons]
    refine (hf a b).bind fun r => ?_
    cases r with
    | done b => trivial
    | yield b => exact ih

theorem require_lockFree {c : Prop} [Decidable c] {e} : (require c e).LockFree := by
  unfold require; split <;> trivial

theorem pure_lockFree {a : α} : (pure a : Prog α).LockFree := trivial
theorem read_lockFree {a} : (read_u32 a).LockFree := ⟨nofun, nofun, fun _ => trivial⟩
theorem write_lockFree {a v} : (write_u32 a v).LockFree := ⟨nofun, nofun, fun _ => trivial⟩
theorem get_m_lockFree : get_m_next.LockFree := ⟨nofun, nofun, fun _ => trivial⟩
theorem set_m_lockFree {v} : (set_m_next v).LockFree := ⟨nofun, nofun, fun _ => trivial⟩
theorem get_h_lockFree : get_h_next.LockFree := ⟨nofun, nofun, fun _ => trivial⟩
theorem set_h_lockFree {v} : (set_h_next v).LockFree := ⟨nofun, nofun, fun _ => trivial⟩

theorem zero_page_out_lockFree (a : u32) : (zero_page_out a).LockFree := by
  unfold zero_page_out
  exact require_lockFree.bind fun _ => Prog.LockFree.bind
    (Prog.LockFree.forIn fun _ _ => write_lockFree.bind fun _ => pure_lockFree) fun _ => pure_lockFree

theorem alloc_meta_page_lockFree : alloc_meta_page.LockFree := by
  unfold alloc_meta_page
  exact get_m_lockFree.bind fun _ => require_lockFree.bind fun _ => get_m_lockFree.bind fun _ =>
    get_m_lockFree.bind fun _ => set_m_lockFree.bind fun _ =>
    (zero_page_out_lockFree _).bind fun _ => pure_lockFree

theorem alloc_heap_page_lockFree : alloc_heap_page.LockFree := by
  unfold alloc_heap_page
  exact get_h_lockFree.bind fun _ => require_lockFree.bind fun _ => get_h_lockFree.bind fun _ =>
    get_h_lockFree.bind fun _ => set_h_lockFree.bind fun _ =>
    (zero_page_out_lockFree _).bind fun _ => pure_lockFree

theorem entry_lockFree {x : u32} {F : u32 → Prog β} (hF : ∀ a, (F a).LockFree) :
    (read_u32 x >>= fun t =>
      if t % 2 = 0 then alloc_meta_page >>= fun a => write_u32 x (a ||| 1) >>= fun _ => pure a >>= F
      else pure ((t >>> 10) <<< 10) >>= F).LockFree := by
  refine read_lockFree.bind fun t => ?_
  split
  · exact alloc_meta_page_lockFree.bind fun _ => write_lockFree.bind fun _ => hF _
  · exact hF _

theorem alloc_lockFree (p : u32) : (alloc p).LockFree := by
  unfold alloc allocWith
  refine require_lockFree.bind fun _ => alloc_heap_page_lockFree.bind fun new => ?_
  refine Prog.LockFree.bind (Prog.LockFree.forIn fun k _ => ?_) fun b => ?_
  · refine entry_lockFree fun mid => ?_
    refine Prog.LockFree.bind (Prog.LockFree.forIn fun i _ => ?_) fun b => ?_
    · refine entry_lockFree fun leaf => ?_
      refine Prog.LockFree.bind (Prog.LockFree.forIn fun j _ => ?_) fun b => ?_
      · refine read_lockFree.bind fun t => ?_
        split
        · exact write_lockFree.bind fun _ => trivial
        · trivial
      · obtain ⟨_ | _, _⟩ := b <;> trivial
    · obtain ⟨_ | _, _⟩ := b <;> trivial
  · obtain ⟨_ | _, _⟩ := b <;> trivial

end LockFree

/-- Soundness of the logic for sequential execution. -/
theorem wp_run {α} {p : u32} {x : Prog α} {Q : α → St → Prop} {E : Err → St → Prop} {s : St}
    (h : wp Eq (SeqGuar p) p x Q E s) (hf : x.LockFree) (hJ : J s) (hL : L p s) :
    ∃ s', s'.m = (x.run p s.m).2 ∧ J s' ∧ L p s' ∧ SeqGuar p s s' ∧
      (∀ a, (x.run p s.m).1 = .ok a → Q a s') ∧
      (∀ e, (x.run p s.m).1 = .error e → E e s') := by
  induction x generalizing s with
  | pure a => exact ⟨s, rfl, hJ, hL, fun q _ => Frame.refl q s, by rintro _ ⟨⟩; exact h, nofun⟩
  | fail e => exact ⟨s, rfl, hJ, hL, fun q _ => Frame.refl q s, nofun, by rintro _ ⟨⟩; exact h⟩
  | op o k ih =>
    have he : ∃ r m', o.exec p s.m = some (r, m') := by
      cases o with
      | acquireM => exact absurd rfl hf.1
      | acquireH => exact absurd rfl hf.2.1
      | _ => exact ⟨_, _, rfl⟩
    obtain ⟨r, m', he⟩ := he
    obtain ⟨o', hJ', hL', hG, hk⟩ := h s rfl hJ hL r m' he
    obtain ⟨s', e, j, l, g, hq⟩ := ih r hk (hf.2.2 r) hJ' hL'
    simp only [Prog.run, he]
    exact ⟨s', e, j, l, fun q hq => (hG q hq).trans (g q hq), hq⟩

/-- **Q3.4** (sequential, multi-process): `alloc` preserves the invariant and does not affect
other processes. It either returns a virtual address mapped to a fresh, zeroed page exclusively
owned by `p`, or fails because memory or the page tables are exhausted. -/
theorem alloc_correct {n p : u32} {M : Machine} (hn : n ≤ 4) (hp : p < n) (hI : Inv n M) :
    let M' := ((alloc p).run p M).2
    Inv n M' ∧
    (∀ q w : u32, q < n → q ≠ p → translate M' q w = translate M q w) ∧
    match ((alloc p).run p M).1 with
    | .ok v => ∃ a, AllocPost n p M v a M'
    | .error e => AllocErr p M e M' := by
  have ⟨hJ, hL⟩ := hI.ghost
  have hp4 : p < 4 := lt_of_lt_of_le' hp hn
  have hw := allocWith_spec hp4 seqR seqG (alloc_meta_page_spec hp4) (alloc_heap_page_spec hp4)
    (s := ⟨M, owner n M⟩) (hL p hp)
  obtain ⟨s', e, j, l, g, hok, herr⟩ := wp_run hw (alloc_lockFree p) hJ (hL p hp)
  have e : s'.m = ((alloc p).run p M).2 := e
  have q4 : ∀ q, q < n → q < 4 := fun q h => lt_of_lt_of_le' h hn
  have hI' : Inv n s'.m := .of_ghost j fun q hq => by
    by_cases c : q = p
    · rw [c]; exact l
    · exact (hL q hq).ext (q4 q hq) (g q c).ext
  intro M'
  rw [show M' = s'.m from e.symm]
  refine ⟨hI', fun q w hq hne => ?_, ?_⟩
  · rw [translate_eq, translate_eq,
      (g q hne).ext.node (q4 q hq) (hL q hq) _ (vnode_valid w)]
  · split
    · rename_i v hv; exact (hok v hv).spec hp hI'
    · rename_i e' he; exact (herr e' he).spec

/-- **Q2** (single process), stated on Listings 1 and 3. -/
theorem Single.alloc_correct {M : Machine} (hI : Inv 1 M) :
    let M' := (Single.alloc.run 0 M).2
    Inv 1 M' ∧
    match (Single.alloc.run 0 M).1 with
    | .ok v => (∃ a, AllocPost 1 0 M v a M' ∧ Single.translate M v = none ∧
        Single.translate M' v = some a)
    | .error e => AllocErr 0 M e M' := by
  rw [Single.alloc_eq]
  have ⟨h1, _, h3⟩ := Mmu.alloc_correct (n := 1) (p := 0) (by decide) (by decide) hI
  refine ⟨h1, ?_⟩
  split at h3
  · obtain ⟨a, h⟩ := h3
    refine ⟨a, h, ?_, ?_⟩
    · rw [Single.translate_eq]; exact h.unmapped _ rfl
    · rw [Single.translate_eq, h.mapped _ rfl, h.v_aligned]; simp
  · exact h3

end Mmu
