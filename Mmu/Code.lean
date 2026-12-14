import Mmu.Prog

/-! # The listings, transcribed -/

namespace Mmu

/-- Python's `range(n)`. -/
abbrev range (n : Nat) : List Nat := List.range n

/-- `u32(i)`: use a loop index as a 32-bit integer. -/
local macro "u32(" x:term ")" : term => `(BitVec.ofNat 32 $x)

/-! ## Listing 4: translation (multi-process) -/

def translate (M : Machine) (proc vaddr : u32) : Option u32 := do
  let k := vaddr >>> 26
  let i := (vaddr >>> 18) % 256
  let j := (vaddr >>> 10) % 256
  let o := vaddr % 1024
  let t := M.mem.read_u32 (proc * 256 + k * 4)
  if t % 2 = 0 then none
  let t := (t >>> 10) <<< 10
  let m := M.mem.read_u32 (t + i * 4)
  if m % 2 = 0 then none
  let m := (m >>> 10) <<< 10
  let p := M.mem.read_u32 (m + j * 4)
  if p % 2 = 0 then none
  let p := (p >>> 10) <<< 10
  return p + o

/-! ## Listing 2: helpers -/

def zero_page_out (paddr : u32) : Prog Unit := do
  require (paddr % 1024 = 0) .misaligned
  for i in range 256 do
    write_u32 (paddr + u32(i) * 4) 0

def alloc_meta_page : Prog u32 := do
  require ((← get_m_next) < h_start) .metaOOM
  let paddr ← get_m_next
  set_m_next ((← get_m_next) + 1024)
  zero_page_out paddr
  return paddr

def alloc_heap_page : Prog u32 := do
  require ((← get_h_next) < (0 - 1024)) .heapOOM   -- `2**32 - 1024` in 32 bits
  let paddr ← get_h_next
  set_h_next ((← get_h_next) + 1024)
  zero_page_out paddr
  return paddr

/-! ## Listing 5: allocation (multi-process)

Parameterised by the two page allocators, since Listing 6 only changes those. -/

def allocWith (alloc_meta_page alloc_heap_page : Prog u32) (p : u32) : Prog u32 := do
  require (0 ≤ p ∧ p ≤ 3) .badPid
  let new_page_paddr ← alloc_heap_page
  for k in range 64 do
    let t ← read_u32 (p * 256 + u32(k) * 4)
    let mid_paddr ←
      if t % 2 = 0 then do
        let mid_paddr ← alloc_meta_page
        write_u32 (p * 256 + u32(k) * 4) (mid_paddr ||| 1)
        pure mid_paddr
      else pure ((t >>> 10) <<< 10)
    for i in range 256 do
      let m ← read_u32 (mid_paddr + u32(i) * 4)
      let leaf_paddr ←
        if m % 2 = 0 then do
          let leaf_paddr ← alloc_meta_page
          write_u32 (mid_paddr + u32(i) * 4) (leaf_paddr ||| 1)
          pure leaf_paddr
        else pure ((m >>> 10) <<< 10)
      for j in range 256 do
        let p_entry ← read_u32 (leaf_paddr + u32(j) * 4)
        if p_entry % 2 = 0 then
          write_u32 (leaf_paddr + u32(j) * 4) (new_page_paddr ||| 1)
          return (u32(k) <<< 26) ||| (u32(i) <<< 18) ||| (u32(j) <<< 10)
  .fail .tableFull

/-- Listing 5, with the helpers of Listing 2. -/
def alloc (p : u32) : Prog u32 := allocWith alloc_meta_page alloc_heap_page p

/-! ## Listing 6: helpers with locks -/

namespace Locked

def alloc_meta_page : Prog u32 := do
  m_lock_acquire
  require ((← get_m_next) < h_start) .metaOOM
  let paddr ← get_m_next
  set_m_next ((← get_m_next) + 1024)
  m_lock_release
  zero_page_out paddr
  return paddr

def alloc_heap_page : Prog u32 := do
  h_lock_acquire
  require ((← get_h_next) < (0 - 1024)) .heapOOM
  let paddr ← get_h_next
  set_h_next ((← get_h_next) + 1024)
  h_lock_release
  zero_page_out paddr
  return paddr

/-- Listing 5, with the helpers of Listing 6. -/
def alloc (p : u32) : Prog u32 := allocWith alloc_meta_page alloc_heap_page p

end Locked

/-! ## Listings 1 and 3: single process -/

namespace Single

def translate (M : Machine) (vaddr : u32) : Option u32 := do
  let k := vaddr >>> 26
  let i := (vaddr >>> 18) % 256
  let j := (vaddr >>> 10) % 256
  let o := vaddr % 1024
  let t := M.mem.read_u32 (k * 4)
  if t % 2 = 0 then none
  let t := (t >>> 10) <<< 10
  let m := M.mem.read_u32 (t + i * 4)
  if m % 2 = 0 then none
  let m := (m >>> 10) <<< 10
  let p := M.mem.read_u32 (m + j * 4)
  if p % 2 = 0 then none
  let p := (p >>> 10) <<< 10
  return p + o

def alloc : Prog u32 := do
  let new_page_paddr ← alloc_heap_page
  for k in range 64 do
    let t ← read_u32 (u32(k) * 4)
    let mid_paddr ←
      if t % 2 = 0 then do
        let mid_paddr ← alloc_meta_page
        write_u32 (u32(k) * 4) (mid_paddr ||| 1)
        pure mid_paddr
      else pure ((t >>> 10) <<< 10)
    for i in range 256 do
      let m ← read_u32 (mid_paddr + u32(i) * 4)
      let leaf_paddr ←
        if m % 2 = 0 then do
          let leaf_paddr ← alloc_meta_page
          write_u32 (mid_paddr + u32(i) * 4) (leaf_paddr ||| 1)
          pure leaf_paddr
        else pure ((m >>> 10) <<< 10)
      for j in range 256 do
        let p ← read_u32 (leaf_paddr + u32(j) * 4)
        if p % 2 = 0 then
          write_u32 (leaf_paddr + u32(j) * 4) (new_page_paddr ||| 1)
          return (u32(k) <<< 26) ||| (u32(i) <<< 18) ||| (u32(j) <<< 10)
  .fail .tableFull

theorem translate_eq (M : Machine) (v : u32) : translate M v = Mmu.translate M 0 v := by
  simp [translate, Mmu.translate]

theorem alloc_eq : alloc = Mmu.alloc 0 := by
  have h : require ((0 : u32) ≤ 0 ∧ (0 : u32) ≤ 3) .badPid = .pure () := by simp [require]
  unfold alloc Mmu.alloc allocWith
  rw [h]
  simp only [BitVec.zero_mul, BitVec.zero_add, BitVec.ofNat_eq_ofNat]
  rfl

end Single
end Mmu
