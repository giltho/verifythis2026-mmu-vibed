import Mmu.Machine

/-! # Programs as trees of atomic machine operations

Both semantics are given to the *same* syntax: `Prog.run` (sequential) here, and the
interleaving semantics in `Mmu.Concurrent`. -/

namespace Mmu

/-- Atomic operations on the machine. -/
inductive Op where
  | read (a : u32) | write (a v : u32)
  | getM | setM (v : u32)
  | getH | setH (v : u32)
  | acquireM | releaseM | acquireH | releaseH

/-- Result type of an operation. -/
abbrev Op.Res : Op → Type
  | .read _ | .getM | .getH => u32
  | _ => Unit

/-- Effect of an operation executed by process `p`; `none` means it is blocked on a lock. -/
def Op.exec (p : u32) : (o : Op) → Machine → Option (o.Res × Machine)
  | .read a, M => some (M.mem.read_u32 a, M)
  | .write a v, M => some ((), { M with mem := M.mem.write_u32 a v })
  | .getM, M => some (M.m_next, M)
  | .setM v, M => some ((), { M with m_next := v })
  | .getH, M => some (M.h_next, M)
  | .setH v, M => some ((), { M with h_next := v })
  | .acquireM, M => if M.m_lock = none then some ((), { M with m_lock := some p }) else none
  | .releaseM, M => some ((), { M with m_lock := none })
  | .acquireH, M => if M.h_lock = none then some ((), { M with h_lock := some p }) else none
  | .releaseH, M => some ((), { M with h_lock := none })

/-- Which assertion of the pseudocode failed. -/
inductive Err where
  | misaligned   -- "Physical address must be page-aligned"
  | metaOOM      -- "Heap page allocation failed: out of memory" (metadata region)
  | heapOOM      -- "Heap page allocation failed: out of memory" (heap region)
  | badPid       -- "Process identifier must be in [0, 3]"
  | tableFull    -- "Page table full: no free virtual address"
  | deadlock     -- sequential execution blocked on a lock (not in the pseudocode)
deriving DecidableEq, Repr

inductive Prog (α : Type) where
  | pure (a : α)
  | fail (e : Err)
  | op (o : Op) (k : o.Res → Prog α)

namespace Prog

protected def bind {α β} : Prog α → (α → Prog β) → Prog β
  | .pure a, f => f a
  | .fail e, _ => .fail e
  | .op o k, f => .op o fun r => (k r).bind f

instance : Monad Prog where
  pure := .pure
  bind := .bind

/-- Sequential execution by process `p`. -/
def run {α} (p : u32) : Prog α → Machine → Except Err α × Machine
  | .pure a, M => (.ok a, M)
  | .fail e, M => (.error e, M)
  | .op o k, M =>
    match o.exec p M with
    | some (r, M') => (k r).run p M'
    | none => (.error .deadlock, M)

end Prog

def read_u32 (a : u32) : Prog u32 := .op (.read a) .pure
def write_u32 (a v : u32) : Prog Unit := .op (.write a v) .pure
def get_m_next : Prog u32 := .op .getM .pure
def set_m_next (v : u32) : Prog Unit := .op (.setM v) .pure
def get_h_next : Prog u32 := .op .getH .pure
def set_h_next (v : u32) : Prog Unit := .op (.setH v) .pure
def m_lock_acquire : Prog Unit := .op .acquireM .pure
def m_lock_release : Prog Unit := .op .releaseM .pure
def h_lock_acquire : Prog Unit := .op .acquireH .pure
def h_lock_release : Prog Unit := .op .releaseH .pure
def require (c : Prop) [Decidable c] (e : Err) : Prog Unit := if c then .pure () else .fail e

end Mmu
