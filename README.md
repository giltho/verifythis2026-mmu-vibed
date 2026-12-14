# VerifyThis 2026, Challenge 3: multi-level page tables in Lean 4

Plain Lean 4 with its bundled `Std` (no Mathlib, no external dependencies). `bv_decide` is used
for the bitvector reasoning. Build and check everything with `lake build`.

| File | Contents |
| --- | --- |
| `Mmu/Machine.lean` | Byte-addressed memory, little-endian `read_u32`/`write_u32`, machine state |
| `Mmu/Prog.lean` | Programs as trees of atomic operations; sequential semantics `Prog.run` |
| `Mmu/Code.lean` | Listings 1–6 |
| `Mmu/Invariant.lean` | Invariant `Inv n`; injectivity and isolation of `translate`; startup state |
| `Mmu/Logic.lean` | Rely/guarantee logic with ghost page ownership; the page-tree lemma `link` |
| `Mmu/Helpers.lean` | `zero_page_out`, `alloc_meta_page`, `alloc_heap_page`, with and without locks |
| `Mmu/Alloc.lean` | Proof of `alloc`, shared by the sequential and concurrent settings |
| `Mmu/Spec.lean` | Ghost-free specification `AllocPost` / `AllocErr` |
| `Mmu/Sequential.lean`, `Mmu/Concurrent.lean` | Final theorems |
| `Mmu/Test.lean` | Executable smoke tests, sequential and interleaved |

## Answers to the questions

See [ANSWERS.md](ANSWERS.md) for a guided explanation.

| Question | Where |
| --- | --- |
| Q1.1, Q3.1 invariant | `Inv n` (`n = 1` single process, `n = 4` multi-process); holds initially: `Startup.inv` |
| Q1.2 injectivity | `Single.translate_injective` |
| Q2 `alloc` | `Single.alloc_correct` |
| Q3.2 injectivity per process | `translate_injective` |
| Q3.3 isolation | `translate_isolation` |
| Q3.4 `alloc` | `alloc_correct` |
| Q4 concurrency | `concurrent_inv` (invariant after every atomic step), `concurrent_alloc_correct`, `concurrent_alloc_error` |

## Modelling notes

- Aligned 32-bit reads and writes are atomic, and memory is sequentially consistent. Zeroing a
  page is 256 separate steps, and `m_next += 1024` is a read followed by a write.
- Locks block while held. An assertion failure stops the process, so one that fails inside
  `alloc_*_page` keeps the lock, as in Listing 6.
- The concurrent theorems are about safety: they say nothing about termination or fairness.
- `bv_decide` checks SAT certificates with compiled code, so the proofs depend on Lean's
  native-evaluation axioms in addition to the three standard ones.
