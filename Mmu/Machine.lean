import Std
import Std.Tactic.BVDecide

/-! # The machine (§2.1): byte-addressed physical memory and allocator state -/

namespace Mmu

abbrev u8 := BitVec 8
abbrev u32 := BitVec 32

/-- Boundary between the metadata and heap regions: 32 MiB. -/
abbrev h_start : u32 := 0x2000000#32

/-- `byte[2**32]`, indexed by physical addresses. -/
abbrev Mem := u32 → u8

/-- Little-endian 32-bit read. -/
def Mem.read_u32 (m : Mem) (a : u32) : u32 :=
  m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- Little-endian 32-bit write. -/
def Mem.write_u32 (m : Mem) (a v : u32) : Mem := fun x =>
  if x = a then v.extractLsb' 0 8
  else if x = a + 1 then v.extractLsb' 8 8
  else if x = a + 2 then v.extractLsb' 16 8
  else if x = a + 3 then v.extractLsb' 24 8
  else m x

/-- The machine. The two locks (holding the id of the owning process) are those of §5;
they are never touched by the sequential programs of §2–§4. -/
structure Machine where
  mem : Mem
  m_next : u32
  h_next : u32
  m_lock : Option u32 := none
  h_lock : Option u32 := none

theorem Mem.read_write_same (m : Mem) (a v : u32) : (m.write_u32 a v).read_u32 a = v := by
  have h1 : a + 1 ≠ a := by bv_decide
  have h2 : a + 2 ≠ a := by bv_decide
  have h3 : a + 3 ≠ a := by bv_decide
  have h4 : a + 2 ≠ a + 1 := by bv_decide
  have h5 : a + 3 ≠ a + 1 := by bv_decide
  have h6 : a + 3 ≠ a + 2 := by bv_decide
  simp only [read_u32, write_u32, h1, h2, h3, h4, h5, h6, ite_true, ite_false]
  bv_decide

theorem Mem.read_write_ne (m : Mem) (a b v : u32) (ha : a % 4 = 0) (hb : b % 4 = 0)
    (h : b ≠ a) : (m.write_u32 a v).read_u32 b = m.read_u32 b := by
  simp only [read_u32, write_u32]
  repeat rw [ite_eq_right (by bv_decide)]

end Mmu
