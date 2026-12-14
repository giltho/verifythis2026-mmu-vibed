import Mmu.Code

/-! # The listings are executable: a smoke test -/

namespace Mmu.Test

/-- A startup machine, with garbage outside of the first page. -/
def M0 : Machine :=
  { mem := fun a => if a < 1024 then 0 else 0xAB, m_next := 1024, h_next := h_start }

def prog : Prog (List u32) := do return [← alloc 0, ← alloc 0, ← alloc 3]

def after : Machine := (prog.run 0 M0).2

#guard (prog.run 0 M0).1.toOption = some [0, 1024, 0]
#guard after.m_next = 1024 * 5 ∧ after.h_next = h_start + 1024 * 3
#guard translate after 0 5 = some (h_start + 5)
#guard translate after 0 1029 = some (h_start + 1029)
#guard translate after 3 7 = some (h_start + 2055)
#guard translate after 1 7 = none
#guard translate after 0 2048 = none

/-! Four processes allocating concurrently, scheduled round-robin, one atomic step at a time. -/

def stepAll : List (u32 × Prog u32) → Machine → List (u32 × Prog u32) × Machine
  | [], M => ([], M)
  | (p, x) :: ts, M =>
    let (x, M) := match x with
      | .op o k => match o.exec p M with
        | some (r, M') => (k r, M')
        | none => (.op o k, M)      -- blocked
      | x => (x, M)
    let (ts, M) := stepAll ts M
    ((p, x) :: ts, M)

def interleave : Nat → List (u32 × Prog u32) × Machine → List (u32 × Prog u32) × Machine
  | 0, c => c
  | n + 1, (ts, M) => interleave n (stepAll ts M)

def conc := interleave 1000 ([0, 1, 2, 3].map fun p => (p, Locked.alloc p), M0)

#guard conc.1.all fun (_, x) => match x with | .pure v => v = 0 | _ => false
#guard conc.2.m_next = 1024 * 9 ∧ conc.2.h_next = h_start + 1024 * 4
#guard [0, 1, 2, 3].map (translate conc.2 · 5) =
  [some (h_start + 5), some (h_start + 1029), some (h_start + 2053), some (h_start + 3077)]

end Mmu.Test
