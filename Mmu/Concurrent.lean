import Mmu.Spec

/-! # Concurrent correctness of `alloc` (Q4)

Four processes run sequences of `alloc` (with the locked helpers of Listing 6), and their
atomic operations are interleaved arbitrarily. -/

namespace Mmu

/-- State of a process. `M0` is a history variable: the machine when `alloc` was called. -/
inductive Thread where
  | idle
  | running (M0 : Machine) (x : Prog u32)
  | returned (M0 : Machine) (v : u32)
  | crashed (M0 : Machine) (e : Err)

structure Config where
  threads : u32 → Thread
  m : Machine

def Config.set (c : Config) (p : u32) (t : Thread) (m : Machine) : Config :=
  ⟨fun q => if q = p then t else c.threads q, m⟩

/-- One step of one process. A process blocked on a lock has no step. -/
inductive Step : Config → Config → Prop
  | call {c p} : p < 4 → c.threads p = .idle →
      Step c (c.set p (.running c.m (Locked.alloc p)) c.m)
  | op {c p M0 o k r m'} : p < 4 → c.threads p = .running M0 (.op o k) →
      o.exec p c.m = some (r, m') → Step c (c.set p (.running M0 (k r)) m')
  | ret {c p M0 v} : p < 4 → c.threads p = .running M0 (.pure v) →
      Step c (c.set p (.returned M0 v) c.m)
  | crash {c p M0 e} : p < 4 → c.threads p = .running M0 (.fail e) →
      Step c (c.set p (.crashed M0 e) c.m)
  | again {c p M0 v} : p < 4 → c.threads p = .returned M0 v →
      Step c (c.set p .idle c.m)

/-- Configurations reachable from startup. -/
inductive Reachable : Config → Prop
  | init {M} : Startup M → Reachable ⟨fun _ => .idle, M⟩
  | step {c c'} : Reachable c → Step c c' → Reachable c'

/-- What is known of process `p`, in terms of the program logic. -/
def ThreadInv (p : u32) (s : St) : Thread → Prop
  | .idle => True
  | .running M0 x => ∃ s1, Rely p s1 s ∧ wp (Rely p) (Guar p) p x (Post p M0) (ErrPost p M0) s1
  | .returned M0 v => Post p M0 v s
  | .crashed M0 e => ErrPost p M0 e s

theorem ThreadInv.rely {p s s' t} (hp : p < 4) (h : ThreadInv p s t) (r : Rely p s s') :
    ThreadInv p s' t := by
  cases t with
  | idle => trivial
  | running M0 x => obtain ⟨s1, h1, h2⟩ := h; exact ⟨s1, h1.trans r, h2⟩
  | returned M0 v => exact h.frame hp r.toFrame
  | crashed M0 e => exact h.frame hp r.toFrame

structure ConfigInv (c : Config) (o : u32 → Option u32) : Prop where
  j : J ⟨c.m, o⟩
  l : ∀ p, p < 4 → L p ⟨c.m, o⟩
  t : ∀ p, p < 4 → ThreadInv p ⟨c.m, o⟩ (c.threads p)

/-- A step of `p` that meets its guarantee preserves the invariants of all processes. -/
theorem ConfigInv.set {c o p t m' o'} (h : ConfigInv c o) (hJ : J ⟨m', o'⟩) (hL : L p ⟨m', o'⟩)
    (hG : Guar p ⟨c.m, o⟩ ⟨m', o'⟩) (ht : ThreadInv p ⟨m', o'⟩ t) :
    ConfigInv (c.set p t m') o' := by
  refine ⟨hJ, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases e : q = p
    · rw [e]; exact hL
    · exact (h.l q hq).ext hq (hG q e).toFrame.ext
  · by_cases e : q = p
    · subst e; simp only [Config.set, ite_true]; exact ht
    · simp only [Config.set, e, ite_false]; exact (h.t q hq).rely hq (hG q e)

theorem ConfigInv.step {c c' o} (h : ConfigInv c o) (hs : Step c c') : ∃ o', ConfigInv c' o' := by
  cases hs with
  | @call p hp ht =>
    refine ⟨o, h.set h.j (h.l p hp) (Guar.refl _ _) ⟨_, Rely.refl _ _, ?_⟩⟩
    exact allocWith_spec hp (fun _ _ h => h) (fun _ _ h => h) (Locked.alloc_meta_page_spec hp)
      (Locked.alloc_heap_page_spec hp) (h.l p hp)
  | @op p M0 o1 k r m' hp ht he =>
    have hi := h.t p hp
    rw [ht] at hi
    obtain ⟨s1, hr, hw⟩ := hi
    obtain ⟨o', hJ, hL, hG, hk⟩ := hw _ hr h.j (h.l p hp) r m' he
    exact ⟨o', h.set hJ hL hG ⟨_, Rely.refl _ _, hk⟩⟩
  | @ret p M0 v hp ht =>
    have hi := h.t p hp
    rw [ht] at hi
    obtain ⟨s1, hr, hw⟩ := hi
    exact ⟨o, h.set h.j (h.l p hp) (Guar.refl _ _) (Post.frame hp hw hr.toFrame)⟩
  | @crash p M0 e hp ht =>
    have hi := h.t p hp
    rw [ht] at hi
    obtain ⟨s1, hr, hw⟩ := hi
    exact ⟨o, h.set h.j (h.l p hp) (Guar.refl _ _) (ErrPost.frame hp hw hr.toFrame)⟩
  | @again p M0 v hp ht =>
    exact ⟨o, h.set h.j (h.l p hp) (Guar.refl _ _) trivial⟩

theorem Reachable.ghost {c} (h : Reachable c) : ∃ o, ConfigInv c o := by
  induction h with
  | init hM =>
    have ⟨hJ, hL⟩ := (hM.inv (n := 4) (by decide)).ghost
    exact ⟨_, hJ, hL, fun _ _ => trivial⟩
  | step _ hs ih => obtain ⟨o, ih⟩ := ih; exact ih.step hs

/-- **Q4**: the machine invariant holds after *every atomic step* of every interleaving. Hence
(`translate_injective`, `translate_isolation`) processes are isolated at all times. -/
theorem concurrent_inv {c} (h : Reachable c) : Inv 4 c.m := by
  obtain ⟨o, h⟩ := h.ghost
  exact .of_ghost h.j h.l

/-- **Q4**: whenever a call to `alloc` by `p`, started in machine `M0`, has returned `v`, then
`v` is mapped to a page that was not allocated at the time of the call, is zeroed, and is
exclusively owned by `p`; the rest of the address space of `p` is as it was at the call. -/
theorem concurrent_alloc_correct {c p M0 v} (h : Reachable c) (hp : p < 4)
    (ht : c.threads p = .returned M0 v) : ∃ a, AllocPost 4 p M0 v a c.m := by
  have hI := concurrent_inv h
  obtain ⟨o, h⟩ := h.ghost
  have hi := h.t p hp
  rw [ht] at hi
  exact Post.spec (s := ⟨c.m, o⟩) hp hI hi

/-- **Q4**: a call to `alloc` only ever fails due to exhaustion. -/
theorem concurrent_alloc_error {c p M0 e} (h : Reachable c) (hp : p < 4)
    (ht : c.threads p = .crashed M0 e) : AllocErr p M0 e c.m := by
  obtain ⟨o, h⟩ := h.ghost
  have hi := h.t p hp
  rw [ht] at hi
  exact ErrPost.spec (s := ⟨c.m, o⟩) hi

end Mmu
