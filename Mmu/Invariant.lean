import Mmu.Code

/-! # The machine invariant (Q1.1, Q3.1) and injectivity of translation (Q1.2, Q3.2, Q3.3) -/

namespace Mmu

/-- Address stored in a page-table entry, if its Present bit is set. -/
def ent (e : u32) : Option u32 := if e % 2 = 0 then none else some ((e >>> 10) <<< 10)

/-- Positions in the page-table tree of a process. -/
inductive Node where
  | mid (k : u32)        -- the mid-level directory below top-level entry `k`
  | leaf (k i : u32)     -- the leaf page table below `k, i`
  | heap (k i j : u32)   -- the heap page mapped at `k, i, j`

def Node.Valid : Node → Prop
  | mid k => k < 64
  | leaf k i => k < 64 ∧ i < 256
  | heap k i j => k < 64 ∧ i < 256 ∧ j < 256

/-- Physical address of the page at a given position of `p`'s tree, if present. -/
def node (M : Machine) (p : u32) : Node → Option u32
  | .mid k => ent (M.mem.read_u32 (p * 256 + k * 4))
  | .leaf k i => (node M p (.mid k)).bind fun t => ent (M.mem.read_u32 (t + i * 4))
  | .heap k i j => (node M p (.leaf k i)).bind fun l => ent (M.mem.read_u32 (l + j * 4))

/-- Where a page at a given position must live: page tables in the *allocated* part of the
metadata region, heap pages in the *allocated* part of the heap region. -/
def InRegion (M : Machine) : Node → u32 → Prop
  | .heap _ _ _, a => h_start ≤ a ∧ a < M.h_next
  | _, a => 1024 ≤ a ∧ a < M.m_next

/-- **The invariant**, for a machine with `n` processes (`n = 1` for §2–3, `n = 4` for §4–5). -/
structure Inv (n : u32) (M : Machine) : Prop where
  m_aligned : M.m_next % 1024 = 0
  m_lower : 1024 ≤ M.m_next
  m_upper : M.m_next ≤ h_start
  h_aligned : M.h_next % 1024 = 0
  h_lower : h_start ≤ M.h_next
  /-- every present entry points into the allocated part of the right region -/
  region : ∀ p nd a, p < n → nd.Valid → node M p nd = some a → InRegion M nd a
  /-- no page is referenced twice, be it by one process or by two different ones -/
  inj : ∀ p p' nd nd' a, p < n → p' < n → nd.Valid → nd'.Valid →
    node M p nd = some a → node M p' nd' = some a → p = p' ∧ nd = nd'

theorem ent_eq_some {e a : u32} (h : ent e = some a) : a % 1024 = 0 := by
  unfold ent at h; split at h
  · cases h
  · injection h with h; bv_decide

theorem ent_link {a : u32} (h : a % 1024 = 0) : ent (a ||| 1) = some a := by
  unfold ent
  rw [ite_eq_right (by bv_decide)]
  congr 1; bv_decide

theorem ent_zero : ent 0 = none := by decide

theorem node_aligned {M p nd a} (h : node M p nd = some a) : a % 1024 = 0 := by
  cases nd with
  | mid k => rw [node] at h; exact ent_eq_some h
  | leaf k i =>
    simp only [node, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; exact ent_eq_some h
  | heap k i j =>
    rw [node, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; exact ent_eq_some h

/-- The position selected by a virtual address. -/
def vnode (v : u32) : Node := .heap (v >>> 26) ((v >>> 18) % 256) ((v >>> 10) % 256)

theorem vnode_valid (v : u32) : (vnode v).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem vnode_inj {v w : u32} (h : vnode v = vnode w) : v >>> 10 = w >>> 10 := by
  unfold vnode at h; injection h with h1 h2 h3; bv_decide

theorem vnode_congr {v w : u32} (h : v >>> 10 = w >>> 10) : vnode v = vnode w := by
  unfold vnode; congr 1 <;> bv_decide

/-- Listing 4 computes the tree walk. -/
theorem translate_eq (M : Machine) (p v : u32) :
    translate M p v = (node M p (vnode v)).map (· + v % 1024) := by
  simp only [translate, vnode, node, ent]
  split <;> simp
  split <;> simp
  split <;> simp

theorem translate_eq_some {M : Machine} {p v b : u32} (h : translate M p v = some b) :
    ∃ a, node M p (vnode v) = some a ∧ a % 1024 = 0 ∧ b = a + v % 1024 := by
  rw [translate_eq, Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  exact ⟨a, h, node_aligned h, rfl⟩

/-- Pages are exclusively owned: if two translations land in the same physical page then they
are by the same process and for the same virtual page. -/
theorem translate_page_inj {n M} (hI : Inv n M) {p p' v v' b b' : u32} (hp : p < n) (hp' : p' < n)
    (h : translate M p v = some b) (h' : translate M p' v' = some b')
    (hb : b >>> 10 = b' >>> 10) : p = p' ∧ v >>> 10 = v' >>> 10 := by
  obtain ⟨a, ha, al, rfl⟩ := translate_eq_some h
  obtain ⟨a', ha', al', rfl⟩ := translate_eq_some h'
  have : a = a' := by bv_decide
  subst this
  have ⟨h1, h2⟩ := hI.inj p p' _ _ a hp hp' (vnode_valid v) (vnode_valid v') ha ha'
  exact ⟨h1, vnode_inj h2⟩

/-- **Q3.2** (and Q1.2): different virtual addresses of a process have different translations. -/
theorem translate_injective {n M} (hI : Inv n M) {p v1 v2 p1 p2 : u32} (hp : p < n)
    (hv : v1 ≠ v2) (h1 : translate M p v1 = some p1) (h2 : translate M p v2 = some p2) :
    p1 ≠ p2 := by
  rintro rfl
  have ⟨_, hpg⟩ := translate_page_inj hI hp hp h1 h2 rfl
  obtain ⟨a, ha, al, e⟩ := translate_eq_some h1
  obtain ⟨a', ha', al', e'⟩ := translate_eq_some h2
  bv_decide

/-- **Q3.3**: translations of different processes never coincide, for any virtual addresses. -/
theorem translate_isolation {n M} (hI : Inv n M) {proc1 proc2 v1 v2 p1 p2 : u32}
    (hp1 : proc1 < n) (hp2 : proc2 < n) (hne : proc1 ≠ proc2)
    (h1 : translate M proc1 v1 = some p1) (h2 : translate M proc2 v2 = some p2) : p1 ≠ p2 := by
  rintro rfl
  exact hne (translate_page_inj hI hp1 hp2 h1 h2 rfl).1

/-- **Q1.2**, stated on Listing 1. -/
theorem Single.translate_injective {M} (hI : Inv 1 M) {v1 v2 p1 p2 : u32} (hv : v1 ≠ v2)
    (h1 : Single.translate M v1 = some p1) (h2 : Single.translate M v2 = some p2) : p1 ≠ p2 := by
  rw [Single.translate_eq] at h1 h2
  exact Mmu.translate_injective hI (by decide) hv h1 h2

/-- Startup state (Figure 1): the first page is zeroed, *the rest of memory is arbitrary*. -/
structure Startup (M : Machine) : Prop where
  m_next : M.m_next = 1024
  h_next : M.h_next = h_start
  m_lock : M.m_lock = none
  h_lock : M.h_lock = none
  zero : ∀ a, a < 1024 → M.mem a = 0

theorem Startup.node_none {M} (h : Startup M) {p : u32} (hp : p < 4) :
    ∀ nd : Node, nd.Valid → node M p nd = none := by
  have mid : ∀ k : u32, k < 64 → node M p (.mid k) = none := by
    intro k hk
    simp only [node, Mem.read_u32]
    rw [h.zero, h.zero, h.zero, h.zero]
    · decide
    all_goals bv_decide
  have leaf : ∀ k i : u32, k < 64 → node M p (.leaf k i) = none := by
    intro k i hk; rw [node, mid k hk]; rfl
  intro nd hv
  cases nd with
  | mid k => exact mid k hv
  | leaf k i => exact leaf k i hv.1
  | heap k i j => rw [node, leaf k i hv.1]; rfl

/-- The invariant holds at startup, for any number of processes up to 4. -/
theorem Startup.inv {M} (h : Startup M) {n : u32} (hn : n ≤ 4) : Inv n M where
  m_aligned := by rw [h.m_next]; decide
  m_lower := by rw [h.m_next]; decide
  m_upper := by rw [h.m_next]; decide
  h_aligned := by rw [h.h_next]; decide
  h_lower := by rw [h.h_next]; decide
  region p nd a hp hv e := by
    rw [h.node_none (by bv_decide) nd hv] at e; cases e
  inj p _ nd _ a hp _ hv _ e := by
    rw [h.node_none (by bv_decide) nd hv] at e; cases e

end Mmu
