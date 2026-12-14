# Challenge 3: a guide to the answers

Code excerpts are lightly abridged; each section names the file to open for the full version.

## Background: two definitions used everywhere

**Programs** (`Mmu/Code.lean`) are the listings, written in `do` notation over atomic machine
operations (read a word, write a word, read `m_next`, acquire a lock, ...):

```lean
def alloc_meta_page : Prog u32 := do
  require ((← get_m_next) < h_start) .metaOOM      -- the pseudocode's `assert`
  let paddr ← get_m_next
  set_m_next ((← get_m_next) + 1024)
  zero_page_out paddr
  return paddr
```

**The page tables are viewed as a tree** (`Mmu/Invariant.lean`). A `Node` is a position in the
tree of a process, and `node M p nd` is the physical page found there, if any:

```lean
inductive Node where
  | mid (k : u32)        -- mid-level directory below top-level entry `k`
  | leaf (k i : u32)     -- leaf page table below `k, i`
  | heap (k i j : u32)   -- heap page mapped at `k, i, j`
```

`translate_eq` proves that `translate` (Listing 4) is this walk, plus the page offset.

## Q1: one process

### Q1.1 Specify the invariant

`Inv n M` is the invariant for `n` processes; here `n = 1`. Besides alignment and bounds of the
two bump pointers, it says two things:

```lean
region : ∀ p nd a, p < n → nd.Valid → node M p nd = some a → InRegion M nd a
inj    : ∀ p p' nd nd' a, p < n → p' < n → nd.Valid → nd'.Valid →
           node M p nd = some a → node M p' nd' = some a → p = p' ∧ nd = nd'
```

1. **`region`**: present entries point to *allocated* pages of the right kind. Page tables are in
   `[1024, m_next)` and heap pages in `[h_start, h_next)`.
2. **`inj`**: no page is referenced from two places. The tables really form a tree.

`Startup.inv` proves that it holds at startup, where only the first page is known to be zero.

### Q1.2 Different virtual addresses have different translations

```lean
theorem Single.translate_injective (hI : Inv 1 M) (hv : v1 ≠ v2)
    (h1 : Single.translate M v1 = some p1) (h2 : Single.translate M v2 = some p2) : p1 ≠ p2
```

Suppose `p1 = p2`. Both addresses then lie in the same heap page, at the same offset. By `inj`,
that page has one position `(k, i, j)` in the tree, so `v1` and `v2` agree on those bits too.
Hence `v1 = v2`, a contradiction. `bv_decide` does the bit-level steps.

## Q2: `alloc` is correct

`Single.alloc_correct` (`Mmu/Sequential.lean`) runs Listing 3 from any machine satisfying the
invariant. The invariant holds afterwards, whether or not `alloc` succeeds. If it returns `v`,
there is a page `a` such that `AllocPost` holds (`Mmu/Spec.lean`):

```lean
in_heap   : h_start ≤ a ∧ a < M.h_next
fresh     : M0.h_next ≤ a                       -- not allocated before the call (`M0`)
unmapped  : ∀ w, w >>> 10 = v >>> 10 → translate M0 p w = none
mapped    : ∀ w, w >>> 10 = v >>> 10 → translate M p w = some (a + w % 1024)
unchanged : ∀ w, w >>> 10 ≠ v >>> 10 → translate M p w = translate M0 p w
zeroed    : ∀ i, i < 256 → M.mem.read_u32 (a + i * 4) = 0
```

(`w >>> 10 = v >>> 10` means "`w` is in the same virtual page as `v`".)

If it fails, `AllocErr` says why: the heap is exhausted, the metadata region is exhausted, or
every virtual address is already mapped. No other failure is possible.

**Why it works.** The key lemma is `link` (`Mmu/Logic.lean`): writing a pointer to a *fresh* page
into an *absent* entry changes the tree at that position only. "Fresh" means owned, zeroed and not
yet in the tree. Being zeroed matters: otherwise, linking a new table would make garbage entries
reachable. All three kinds of link in `alloc` (mid, leaf, heap) use this one lemma.

The loops carry the invariant `Base` (`Mmu/Alloc.lean`): the address space is unchanged so far, and
the new heap page is still fresh.

## Q3: several processes

### Q3.1 Specify the invariant

It is the same `Inv`, now with `n = 4`. The top-level directory of `p` starts at `p * 256`:

```lean
| .mid k => ent (M.mem.read_u32 (p * 256 + k * 4))
```

`inj` ranges over two processes `p` and `p'`, so it also says that processes share no page tables
and no heap pages.

### Q3.2 Injectivity within a process

`translate_injective` is the argument of Q1.2 for any process `p < n`. Q1.2 is the case `p = 0`.

### Q3.3 Isolation between processes

```lean
theorem translate_isolation (hI : Inv n M) (hp1 : proc1 < n) (hp2 : proc2 < n)
    (hne : proc1 ≠ proc2) (h1 : translate M proc1 v1 = some p1)
    (h2 : translate M proc2 v2 = some p2) : p1 ≠ p2
```

If `p1 = p2`, both processes map the same heap page, and `inj` gives `proc1 = proc2`.

### Q3.4 `alloc` is correct

`alloc_correct` gives the guarantees of Q2 for any process `p`, and adds:

- **Exclusive ownership**, a field of `AllocPost`: whoever reaches page `a` is `p`, through `v`.

  ```lean
  exclusive : ∀ q w b, q < n → translate M q w = some b → b >>> 10 = a >>> 10 →
                q = p ∧ w >>> 10 = v >>> 10
  ```

- **No effect on others**: `translate M' q w = translate M q w` for every other process `q`.

## Q4: concurrency

**The model** (`Mmu/Concurrent.lean`). Each `Step` executes one atomic operation of one process,
chosen arbitrarily. Processes may call `alloc` repeatedly. A process waiting for a held lock has
no step.

**The results**, for every configuration reachable from startup:

```lean
theorem concurrent_inv (h : Reachable c) : Inv 4 c.m

theorem concurrent_alloc_correct (h : Reachable c) (hp : p < 4)
    (ht : c.threads p = .returned M0 v) : ∃ a, AllocPost 4 p M0 v a c.m
```

1. The invariant holds after *every atomic step*, not just between calls, so Q3.2 and Q3.3 hold
   at all times.
2. Each `alloc` that returns meets the specification of Q3.4, where `M0` is the machine at the
   time of the call. Failures are again only due to exhaustion (`concurrent_alloc_error`).

**Why it works.** The proof tracks which process owns each page. This ownership map is ghost state:
it exists only in the proof. Each process relies on the others to follow two rules (`Rely`), and
follows them itself:

```lean
own    : ∀ a, Own s p a → Own s' p a ∧ s'.m.mem.read_u32 a = s.m.mem.read_u32 a
m_lock : s.m.m_lock = some p → s'.m.m_lock = some p ∧ s'.m.m_next = s.m.m_next
```

1. **Others never change what I own.** Page-table walks and page zeroing therefore need no lock.
2. **While I hold a lock, its bump pointer does not move** (likewise for `h_lock`). Two processes
   therefore never obtain the same page.

`alloc` itself is proved once, in `allocWith_spec`, for any level of interference. Q2 and Q3 use it
with no interference, and Q4 uses it with `Rely`.

**Not covered**: this is a safety result. It does not show that `alloc` eventually returns under
every schedule. In particular, an assertion that fails while holding a lock never releases it, as
in Listing 6.
