# Rust semantics citation-to-Lean coverage and implementation plan

The baseline is `main` at `01cc55846879240cc5dcee0af66351223b189594` (2026-11-30).
This document maps three foundational Rust semantics papers—**RustBelt** (POPL 2018),
**Stacked Borrows** (POPL 2020), and **Tree Borrows** (PLDI 2025)—against their
authoritative papers, supplements, Coq/Rocq mechanizations, and living Miri
implementations, audits what is currently checked in Lean on `main`, and lays out a
dependency-ordered implementation plan with staged, tractable, kernel-checked increments.
[Main snapshot](https://github.com/hiloopai/silmaril-lean/tree/01cc55846879240cc5dcee0af66351223b189594)

**Scope and coordination boundary.** This document is a documentation-only audit and
plan. It does not modify shared Lean code and does not claim ownership of cross-model
relationships, shared RVSDG/action-script adapters, or concrete Rust/MIR syntax. Those
interfaces sit in parent scope alongside PR `#5655` (open: typed state-threaded action
scripts lowered to RVSDG) and the landed typed-import institution (`#5650`). External
Coq/Rocq mechanizations are never equated with Lean verification: every row below keeps
external Coq/Rocq evidence strictly separate from Lean kernel checks.

## Evidence legend

| Status | Meaning |
| --- | --- |
| **Verified in Lean** | A general theorem matching the stated paper definition or law is proved in Lean on `main` under the repository's axiom policy (`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`). |
| **Fragment in Lean** | A restricted operational slice, local step characterization, or concrete `rfl`/`#guard` replay exists on `main`, with explicit omissions relative to the paper. |
| **Not checked in Lean** | Not yet mechanized or proved in Lean on `main` (even if mechanized externally in Coq/Rocq or implemented in Miri). |

## Authoritative sources and provenance

Each paper has distinct artifacts across up to four layers: (1) accepted paper,
(2) technical appendix / supplement, (3) frozen conference Coq/Rocq mechanization and
archival bundle, and (4) living mechanization / Miri implementation.

### 1. RustBelt (POPL 2018)

- **Accepted paper:** Ralf Jung, Jacques-Henri Jourdan, Robbert Krebbers, and Derek
  Dreyer, *RustBelt: Securing the Foundations of the Rust Programming Language*, PACMPL
  2(POPL), Article 66, January 2018. DOI:
  [10.1145/3158154](https://doi.org/10.1145/3158154).
  Authors' PDF ([paper.pdf](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf), 34 pp.):
  SHA-256 `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9`.
- **Technical appendix:**
  [appendix.pdf](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf) (39 pp.),
  SHA-256 `a49b24dbb220d539aa5c70c6e09ea6ed48c8adb01568857ffc456bae0f7dfc83`.
- **Frozen Coq mechanization (`lambda-rust`):**
  [gitlab.mpi-sws.org/iris/lambda-rust](https://gitlab.mpi-sws.org/iris/lambda-rust/-/tree/popl18)
  (formerly `FP/LambdaRust-coq`), tag `popl18` at commit
  `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31` (AEC tag `popl18-aec` at
  `6b837bc4ca3ed35a5cc8da2d6f2877b6b5967d43`). Built originally on Coq 8.6.1/8.7.0,
  SSReflect 1.6.4, and Iris. Source inspected directly: zero `Axiom` or `Admitted`
  declarations in `theories/` (the `Parameter` items in `theories/lifetime/lifetime_sig.v`
  form a Coq `Module Type` sealed and discharged by `theories/lifetime/model/`).
- **Zenodo archival VM:** [zenodo.org/records/1115560](https://zenodo.org/records/1115560)
  (DOI `10.5281/zenodo.1115560`, `popl18-artifact.zip`, 1.54 GB, MD5
  `c4b564643cd7425179185ad39a044898`).
- **Living mechanization:** `iris/lambda-rust` `master` at
  `89f1eef610cab3603960286485c37b597aa730be` (2026-11-30 snapshot). No Miri
  implementation corresponds directly to `λRust`.

### 2. Stacked Borrows (POPL 2020)

- **Accepted paper:** Ralf Jung, Hoang-Hai Dang, Jeehoon Kang, and Derek Dreyer,
  *Stacked Borrows: An Aliasing Model for Rust*, PACMPL 4(POPL), Article 41, January
  2020. DOI: [10.1145/3371109](https://doi.org/10.1145/3371109).
  Authors' PDF ([paper.pdf](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf),
  32 pp.): SHA-256 `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.
- **Technical appendix:**
  [appendix.pdf](https://plv.mpi-sws.org/rustbelt/stacked-borrows/appendix.pdf) (14 pp.),
  SHA-256 `30b01c304f1dd71099e070a6783217067e2c74363aaa9c1592c617261db5e0e2`.
- **Frozen Coq mechanization (`stacked-borrows`):**
  [gitlab.mpi-sws.org/FP/stacked-borrows](https://gitlab.mpi-sws.org/FP/stacked-borrows/-/tree/popl20),
  tag `popl20` at commit `1e98a4b8b70684247390b3cfee5c68b1a889ab30`. Built originally on
  Coq 8.9.1, Paco, Equations, and **Iris resource algebras (`cmra`) only** (the Iris
  separation logic and step-indexing are *not* used). Source inspected directly: zero
  `Axiom` or `Admitted` declarations in `theories/`.
- **Zenodo archival VM:** [zenodo.org/records/3541779](https://zenodo.org/records/3541779)
  (DOI `10.5281/zenodo.3541779`, `Stacked_Borrows_artifact.2019.11.13.zip`, 2.07 GB, MD5
  `158a237717717984875a6497ff54c0a`).
- **Living mechanization:** `FP/stacked-borrows` `master` at
  `d1471b10fe4cb4f506371b2e3acdd927d0a0c076`. (Note: a later concurrent Simuliris
  mechanization of Stacked Borrows lives in `iris/simuliris` `theories/stacked_borrows/`,
  associated with Simuliris POPL 2022 rather than POPL 2020.)
- **Living Miri implementation:** The POPL 2020 artifact README pins
  [rust-lang/miri `src/stacked_borrows.rs` at `d4e4fe71e6a9568f5d081d99f1c621c5a4ddd7db`](https://github.com/rust-lang/miri/blob/d4e4fe71e6a9568f5d081d99f1c621c5a4ddd7db/src/stacked_borrows.rs);
  living `rust-lang/miri` `HEAD` at `ac0f314b38ff7f004b22e4161a45e590e765ef04` implements
  Stacked Borrows under `src/borrow_tracker/stacked_borrows/`.

### 3. Tree Borrows (PLDI 2025)

- **Accepted paper:** Neven Villani, Johannes Hostert, Derek Dreyer, and Ralf Jung,
  *Tree Borrows*, PACMPL 9(PLDI), June 2025. DOI:
  [10.1145/3735592](https://doi.org/10.1145/3735592).
  Author-hosted camera-ready PDF
  ([2025-pldi-tree-borrows.pdf](https://research.ralfj.de/papers/2025-pldi-tree-borrows.pdf),
  24 pp.): SHA-256 `2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80`.
  Paper webpage: [plf.inf.ethz.ch/research/pldi25-tree-borrows.html](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html).
- **Zenodo artifact (frozen PLDI 2025 bundle):**
  [zenodo.org/records/15002703](https://zenodo.org/records/15002703) (DOI
  `10.5281/zenodo.15002703`). Contains:
  - `coq_artifact.zip` (2.06 MB, MD5 `2459c03c413abaec74c8bd83bfaa61f8`, SHA-256
    `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`) — downloaded and
    inspected directly (`coq_artifact/simuliris/theories/tree_borrows/`). Zero `Axiom`,
    `Admitted`, or `Parameter` declarations in `theories/tree_borrows/`; inherits
    Simuliris's two global Coq axioms (`constructive_indefinite_description` and
    `classic`, documented in `Coq_README.md`).
  - `Coq_README.md` (SHA-256
    `d5083a2369f8efaa1f2b52c0b49a76a74aa9b0d65217f2b2ee28a3d6614f93c7`) and `README.md`
    (SHA-256 `8b8ca2f3a0910efe96b28613645fb346a9e4d5c306d2df8e4916d9b042b9202`).
  - Prebuilt Docker and Crater archives (`docker_image_coq.tar.bz2`,
    `docker_image_experiment.tar.bz2`, `crater-at-home-latest-docker.tar.bz2`,
    `log_output_30000.tar.gz`, `experiment_artifact.tgz`).
- **Living Rocq/Coq mechanization:**
  [gitlab.mpi-sws.org/iris/simuliris](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/master/theories/tree_borrows),
  `master` at `e3abfcdc301f92250d4227fc03c00463bf57b982` (2026-11-30 snapshot).
- **Living Miri implementation:** `rust-lang/miri` `HEAD` at
  `ac0f314b38ff7f004b22e4161a45e590e765ef04` under `src/borrow_tracker/tree_borrows/`
  (enabled via `-Zmiri-tree-borrows`).

### Explicitly inaccessible or unexecuted evidence

| Source | Status and boundary |
| --- | --- |
| ACM DL PDF endpoint `https://dl.acm.org/doi/pdf/10.1145/3735592` | Blocked by Cloudflare bot challenge for non-browser `curl`; the author-hosted PLDI 2025 PDF (`2025-pldi-tree-borrows.pdf`, SHA-256 above) was inspected instead. |
| Multi-GB Zenodo VM / Docker / Crater archives (`popl18-artifact.zip` 1.54 GB; `Stacked_Borrows_artifact.2019.11.13.zip` 2.07 GB; `docker_image_coq.tar.bz2` 1.08 GB; `docker_image_experiment.tar.bz2` 2.16 GB; `crater-at-home-latest-docker.tar.bz2` 3.48 GB; `log_output_30000.tar.gz` 547 MB) | Not downloaded or executed. Coq/Rocq sources were audited directly from the pinned `popl18` tag, `popl20` tag, and Zenodo `coq_artifact.zip`; Coq/Rocq compilation was not re-run in this sandbox. |
| Living `rust-lang/miri` test suite | Not built or executed as a differential oracle in this audit; only commit hashes and module paths are pinned. |

## Landed Lean baseline on `main`

Four PRs are already merged into `main` at `01cc55846879240cc5dcee0af66351223b189594`;
one related PR (`#5655`) is open in parent scope.

| PR | Status | Lean modules / docs | What is actually checked in Lean |
| --- | --- | --- | --- |
| `#5646` | Merged | [`Silmaril/Semantics/Rust/RustBelt/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/RustBelt/Tests.lean), [`Proofs/.../Cell.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Cell.lean) | Standalone sequential `Cell<i32>` vs ordinary shared `BitVec 32` store (`step`, `run`, `AdmittedTrace`). Proves `step_preserves_ordinary` and `admittedTrace_preserves_ordinary`; concrete `rfl` tests cover the §2.5.1 aliased `Cell` `set`/`get` scenario and all 5 fault cases. No `λRust`, no Iris, no concurrency, no lifetimes. |
| `#5644` | Merged | [`Silmaril/Semantics/Rust/StackedBorrows/Defs.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Tests.lean), [`Proofs/.../Write.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/Write.lean) | Single-location, `Unique`-only, unprotected borrow stack (`writeStack`, `step`, `run`, `AdmittedTrace`). Proves `step_write_of_split`, `step_write_of_not_mem`, `step_retag_of_split`, `step_retag_of_not_mem` (top-first stack convention matching Coq `bor_semantics.v`, reversing the paper's bottom-first convention); `rfl`/`decide` trace tests. No reads, no `SharedRO`/`SharedRW`/`Disabled`, no protectors, no `UnsafeCell`, no simulation. |
| `#5645` | Merged | [`Silmaril/Semantics/Rust/TreeBorrows/Defs.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Thms.lean), [`Checks.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Checks.lean) | Single initialized byte (`UInt8`) unprotected, non-interior-mutable tree (`Tag := List Nat`, `Permission` = `reserved`/`unique`/`frozen`/`disabled`, `accessRelation`, `transition`, `State.step`, `State.run`, `AdmittedTrace`). Proves `accessRelation_eq_local_iff` and `transition_eq_none_iff`; 10 `#guard` checks cover §2.2 Examples 7–8 and implicit-read freezing. No `ReservedIM`, no protectors/conflicted states, no protector-end accesses, no lazy initialization, no multi-byte memory, no simulation. |
| `#5650` | Merged | [`Silmaril/SSA/RVSDG/Institution/Imports/Defs.lean`](../../Silmaril/SSA/RVSDG/Institution/Imports/Defs.lean), [`Thms.lean`](../../Silmaril/SSA/RVSDG/Institution/Imports/Thms.lean), [`Examples.lean`](../../Silmaril/SSA/RVSDG/Institution/Imports/Examples.lean), [doc](rvsdg/semantics/rvsdg-import-institution.md) | Named-import RVSDG signature category (`Signature`, `Signature.Hom`, `Signature.toRVSDG`, `Model.ofImports`, `Imports.inst`) with proved `Equation.satisfaction` over total deterministic models. Reusable semantic boundary for state-threaded action scripts; no Rust semantics wired yet. |
| `#5655` | Open (parent scope) | `Silmaril/SSA/RVSDG/ActionScript/*`, `Silmaril/Languages/Rust/ActionScript/Defs.lean` | Monadic RVSDG lowering for finite typed action scripts (`ActionScript.run_lower`) with a checked-byte Rust fixture. Parent scope; not modified or owned here. |

---

## Matrix 1: RustBelt (POPL 2018)

### Formal definitions

| Paper concept and location | Coq artifact (`lambda-rust` `popl18`) | Lean status on `main` |
| --- | --- | --- |
| `λRust` CPS syntax: values, paths, instructions, function bodies, continuations (§3.1) | `theories/lang/lang.v` (`expr`, `val`, `order`, `base_lit`) | **Not checked in Lean** |
| Operational semantics & heap with two-step non-atomic accesses (`Na1Ord`/`Na2Ord`), `ScOrd` atomics, `CAS`, `Alloc`/`Free`, `Fork`, and lock states `RSt n` / `WSt` (§3.2) | `theories/lang/lang.v`, `heap.v`, `lifting.v` (`head_step`, `lock_state`) | **Not checked in Lean** |
| Data-race predicate: `next_access_head`, `next_accesses_threadpool`, `nonracing_threadpool` (§3.2, §7) | `theories/lang/races.v` | **Not checked in Lean** |
| Syntactic typing judgments (`Γ \| E; L \| T₁ ⊢ I ⊢ x. T₂`, `Γ \| E; L \| K; T ⊢ F`) and rules (Figs. 1–2, §3.3) | *Omitted as a syntactic inductive in Coq*: each rule is proved directly as a semantic typing lemma in `theories/typing/*.v` (see README table) | **Not checked in Lean** |
| Semantic domain of types (`type`: size, `ty_own`, `ty_shr`, `ty_shr_mono`, `ty_own_size`, `Copy`/`Send`/`Sync`) (§4.1–§4.3) | `theories/typing/type.v`, `base.v`, `own.v`, `uniq_bor.v`, `shr_bor.v`, `product.v`, `sum.v`, `function.v`, `cont.v`, `uninit.v`, `int.v`, `bool.v` | **Not checked in Lean** |
| Lifetime logic: full borrows `&{κ}P`, lifetime tokens `q.[κ]`, dead lifetimes `[†κ]`, inclusion `κ ⊑ κ'`, intersection `κ ⊓ κ'`, `static` (§5.1–§5.2, Fig. 4) | `theories/lifetime/lifetime_sig.v`, `lifetime.v`, `model/{definitions,creation,borrow,borrow_sep,reborrow,faking,accessors,primitive}.v` | **Not checked in Lean** |
| Fractured borrows `&frac{κ}P` and non-atomic persistent borrows `&na{κ, p}P` / thread token `[Na : t]` (§5.3 Fig. 5, §6.1 Fig. 6) | `theories/lifetime/frac_borrow.v`, `na_borrow.v`, `at_borrow.v` | **Not checked in Lean** |
| Semantic typing judgments (`⊨ I ⊨`, `⊨ F`) and context interpretations (`⟦E⟧`, `⟦L⟧`, `⟦T⟧`, `⟦K⟧`) (§7) | `theories/typing/programs.v`, `lft_contexts.v`, `type_context.v`, `cont_context.v` | **Not checked in Lean** |
| `Cell<T>` interior mutability model (§2.5.1, §6.1) | `theories/typing/lib/cell.v` (`cell`, `cell_new`, `cell_get`, `cell_set`, `cell_into_inner`) | **Fragment in Lean**: `Silmaril.Semantics.Rust.RustBelt` models sequential `Cell<i32>` vs ordinary shared words with `step_preserves_ordinary` / `admittedTrace_preserves_ordinary` (no lifetimes, no `!Sync` thread-token proof, no `λRust` body). |
| Unsafe standard-library & crate verifications: `Mutex`/`MutexGuard` (§2.5.2, §6.2), `RefCell`/`Ref`/`RefMut`, `Rc`/`Weak`, `Arc`, `RwLock`/guards, `mem::swap`, `thread::spawn`, `join`, `take_mut::take`, `Option`, `panic` | `theories/typing/lib/{mutex/*,refcell/*,rc/*,arc.v,rwlock/*,swap.v,spawn.v,join.v,take_mut.v,option.v,panic.v,diverging_static.v,fake_shared_box.v}` | **Not checked in Lean** |

### Principal results

| Result & location | Precise statement and assumptions | Coq artifact & proof dependencies | Lean status |
| --- | --- | --- | --- |
| **Theorem 7.1** (Fundamental theorem of logical relations, §7 p. 66:29) | For every inference rule of the `λRust` type system (Figs. 1–2 and appendix), replacing `⊢` with semantic typing `⊨` yields a valid Iris theorem. Enables compositional linking of syntactically typed safe code with semantically typed unsafe libraries. *Assumption:* semantic types satisfy the type invariants (`ty_own`, `ty_shr`, `Copy`/`Send`/`Sync` where required) and lifetime contexts satisfy `elctx_interp`/`llctx_interp`. | `theories/typing/*.v` (28+ per-rule semantic lemmas, e.g. `type_let'`, `type_call'`, `type_newlft`, `type_endlft`, `tctx_borrow`, `tctx_reborrow_uniq`, `read_own_copy`, `write_uniq`). Depends on Iris (step-indexed `iProp`, invariants, `na_invariants`, `frac`, `fupd`, IPM) + full `lifetime` logic. | **Not checked in Lean** |
| **Theorem 7.2** (Adequacy / Type soundness & DRF, §7 p. 66:29) | If `main : val` satisfies `∀ `{typeG typeΣ}, typed_val main (fn(∅) → unit)`, then for every reachable configuration `rtc step ([main [exit_cont]], ∅) (t, σ)`: (1) `nonracing_threadpool t σ` (no two threads are simultaneously poised for conflicting accesses where at least one is non-atomic or a `Free`), and (2) `∀ e ∈ t, is_Some (to_val e) ∨ reducible e σ` (no thread is stuck / memory-safe). | `theories/typing/soundness.v` (`type_soundness`, `type_soundness_closed`) + `theories/lang/races.v` (`safe_nonracing`, `adequate_nonracing`) + `theories/lang/adequacy.v` (`lrust_adequacy`). Depends on Iris WP adequacy, `lft_init`, `na_alloc`, `typeΣ` CMRAs. | **Not checked in Lean** |
| **Lifetime logic soundness** (§5, Figs. 4–5, §6.1 Fig. 6) | Every rule of the lifetime logic (creation, fractional tokens, dead persistence, borrow creation/splitting/shortening/access/reborrowing, lifetime intersection/inclusion, fractured borrows, non-atomic persistent borrows) is sound in Iris over `lftΣ`. | `theories/lifetime/model/*.v`, `lifetime.v`, `frac_borrow.v`, `na_borrow.v`. Depends on Iris cancelable invariants, saved propositions, `frac`/`auth`/reservation CMRAs, step-indexing, later modality. | **Not checked in Lean** |
| **Unsafe library safety** (§6.1–§6.2, §1.2) | Semantic well-typedness (`typed_val` / `typed_body`) of `Cell`, `RefCell`, `Rc`/`Weak`, `Arc`, `Mutex`, `RwLock`, `mem::swap`, `thread::spawn`, `join`, `take_mut::take` against their Rust API signatures (including `Send`/`Sync` traits where applicable). | `theories/typing/lib/*.v`. Depends on Theorem 7.1 infrastructure + Iris `na_inv` (`Cell`, `RefCell`, `Rc`) / atomic invariants (`Arc`, `Mutex`, `RwLock`, `spawn`, `join`). | **Fragment in Lean** (`Cell` sequential ordinary-slot preservation only in `#5646`; all other libraries and `λRust` proofs **Not checked in Lean**). |

### Admissions, exclusions, and paper-vs-artifact notes (RustBelt)

- **No syntactic type checker in Coq:** The POPL 2018 artifact proves semantic typing
  rules directly rather than defining a syntactic `⊢` judgment and proving a single
  induction over derivations; safe examples in `theories/typing/examples/` are checked
  by applying the semantic lemmas via `solve_typing`.
- **Memory model:** Uses sequentially consistent atomics (`ScOrd`) plus two-step
  non-atomic accesses (`Na1Ord`/`Na2Ord`) to catch data races as stuck states; relaxed
  C11/Rust atomics are excluded (addressed later by RustBelt Meets Relaxed Memory, PLDI
  2020).
- **Language exclusions:** No stack unwinding (panics diverge/abort in `panic.v`), no
  trait objects / dynamic dispatch, no unsized types, no MIR-to-`λRust` compiler, and no
  aliasing-based compiler optimizations (those belong to Stacked Borrows / Tree Borrows).

---

## Matrix 2: Stacked Borrows (POPL 2020)

### Formal definitions

| Paper concept and location | Coq artifact (`stacked-borrows` `popl20`) | Lean status on `main` |
| --- | --- | --- |
| Core calculus syntax: values, scalars (`ScPtr l tag`, `ScFnPtr`, `ScInt`, `ScPoison`), places, types (including `UnsafeCell` / freeze sensitivity), expressions, `Retag`, `Call`/`InitCall`/`EndCall` (§6.1, Appendix §1) | `theories/lang/lang_base.v`, `type.v`, `subst_map.v` | **Not checked in Lean** |
| Borrow items, tags (`Tagged ptr_id \| Untagged`), permissions (`Unique`, `SharedRW`, `SharedRO`, `Disabled`), protectors (`option call_id`), borrow stacks (§3.1–§3.5, §4.1, §6.1 Fig. 2) | `theories/lang/lang_base.v`, `bor_semantics.v` (top-first list convention, reversing paper's bottom-first convention) | **Fragment in Lean**: `Silmaril.Semantics.Rust.StackedBorrows.Defs` has `Tag := Nat` and a top-first `List Tag` of unprotected `Unique` items only. |
| Access semantics: `Grants`, `FindGranting`, `FindFirstWIncompat`, `Access` (read & write, protector check `check_protector`, disabling `Unique` on read), `MemAccessed` (§6.2 Fig. 3) | `theories/lang/bor_semantics.v` (`grants`, `find_granting`, `find_first_write_incompatible`, `remove_check`, `replace_check`, `access1`, `memory_read`, `memory_written`) | **Fragment in Lean**: `writeStack` + `step (.write ...)` implement `Unique`-only unprotected whole-location writes (`step_write_of_split`, `step_write_of_not_mem`). Reads, other permissions, protectors, multi-byte loops absent. |
| Deallocation under active protectors: `Dealloc`, `MemDeallocated` (§4.1, §6.1 Fig. 2) | `theories/lang/bor_semantics.v` (`dealloc1`, `memory_deallocated`) | **Not checked in Lean** |
| Retagging & interior mutability: `GrantTag`, `Reborrow`, `Retag` (`Default`, `FnEntry`, `TwoPhase`, `Raw`), `FrozenIter` / `visit_freeze_sensitive` (§5, §6.3 Fig. 4) | `theories/lang/bor_semantics.v` (`grant`, `reborrow`, `reborrowN`, `retag_ref`, `retag`, `adding_protector`, `visit_freeze_sensitive`, `unsafe_action`) | **Fragment in Lean**: `step (.retag parent)` implements `Default` mutable-reference unprotected retag on one cell (`step_retag_of_split`, `step_retag_of_not_mem`). `FnEntry`, `TwoPhase`, `Raw`, `SharedRO`/`SharedRW`, `UnsafeCell` absent. |
| Expression + borrow operational semantics (`OS-access`, `OS-retag`, `OS-init-call`, `OS-end-call`, `OS-alloc`, `OS-dealloc`) (§6.1 Fig. 2) | `theories/lang/expr_semantics.v`, `bor_semantics.v` (`bor_step`), `lang.v`, `steps_wf.v` | **Not checked in Lean** |
| Observable program behaviors: finite value termination, UB (stuck), infinite silent divergence (`behave` via Paco greatest fixpoint) (§7.2, Appendix §2) | `theories/sim/behavior.v` (`behave_`, `behave`, `behave_prog`) | **Not checked in Lean** |
| Resource-algebra-indexed rely-guarantee local/global simulation (`Res` CMRA, global invariant `wsat`, `sim_local_body`, `sim_local_fun`, `sim_local_funs`, `sim_simple`) (§7.2, Appendix §2) | `theories/sim/{cmra,invariant,viewshift,local,global,simple,refl,body,left_step,right_step,refl_step}.v` | **Not checked in Lean** |

### Principal results

| Result & location | Precise statement and assumptions | Coq artifact & proof dependencies | Lean status |
| --- | --- | --- | --- |
| **Simulation adequacy & reflexivity** (§7.2, Appendix §2) | `sim_prog_sim_classical`: given `stuck_decidable_1 prog_src`, `has_main prog_src`, and `sim_local_funs wsat vrel prog_src prog_tgt end_call_sat`, `behave_prog prog_tgt ⊆ behave_prog prog_src` (every terminating value, divergence, or UB of `prog_tgt` is a behavior of `prog_src`; if `prog_src` has no UB, `prog_tgt` has no UB and agrees on termination/divergence). `sim_mod_funs_refl`: every well-formed unchanged function simulates itself. `classically_stuck_decidable` discharges `stuck_decidable` from LEM. | `theories/sim/{program,global_adequacy,local_adequacy,refl}.v`. Depends on **Paco** (coinduction) + **Iris CMRAs only** (NO Iris logic, NO step-indexing). | **Not checked in Lean** |
| **Example 1** (Hoisting read of `&mut` across unknown code, §3.4) | Replacing `ex1_unopt` with `ex1_opt` (hoisting `Copy *x` above unknown call `g()` after writing `42` through a default-retagged `&mut i32`) refines program behavior for any well-formed context `prog` under `stuck_decidable`. | `theories/opt/ex1.v` (`ex1_sim_fun`, `Corollary ex1`). Plus companion `ex1_down.v` (`ex1_down_sim_fun`, sinking read, not in paper). | **Not checked in Lean** |
| **Example 2** (Hoisting read of `&T` across unknown code, §3.6–§3.7) | Replacing `ex2_unopt` with `ex2_opt` (hoisting `Copy *x` above unknown call `f()` for a default-retagged `&i32`, exploiting `SharedRO`) refines program behavior for any well-formed `prog` under `stuck_decidable`. | `theories/opt/ex2.v` (`ex2_sim_body`, `Corollary ex2`). | **Not checked in Lean** |
| **Example 2 (downward / with protector)** (Sinking read of protected `&T` across unknown code, §4, §4.2) | Replacing `ex2_down_unopt` with `ex2_down_opt` (moving read of `FnEntry`-protected `&i32` *down* past unknown call `f()` that might deallocate or mutate without protector) refines program behavior under `stuck_decidable`. | `theories/opt/ex2_down.v` (`ex2_down_sim_fun`, `Corollary ex2_down`). | **Not checked in Lean** |
| **Example 3 / 3 (downward)** (Hoisting/sinking writes & eliminating redundant writes on protected `&mut`, §4, §4.2) | Eliminating/reordering writes on `FnEntry`-protected `&mut i32` across unknown calls (`ex3_1_sim_fun`, `ex3_2_sim_fun`, `ex3_down_1_sim_fun`, `ex3_down_2_sim_fun`) refines program behavior under `stuck_decidable`. | `theories/opt/ex3.v`, `theories/opt/ex3_down.v`. | **Not checked in Lean** |
| **Miri empirical evaluation** (§7.1) | Implementation of Stacked Borrows in Miri (`src/stacked_borrows.rs`) tested against the Rust standard library test suite; counterexamples (`example1`, `example2`, `example2_down`) rejected by Miri. | External Miri (`d4e4fe71...`), not mechanized in Coq. | **Not checked in Lean** |

### Admissions, exclusions, and paper-vs-artifact notes (Stacked Borrows)

- **Strictly sequential in POPL 2020:** `theories/lang/concurrency.v` in `popl20` is
  explicitly commented out (`Unused for now`, `THIS DOES NOT BUILD`). Concurrency for
  Stacked Borrows was mechanized later in Simuliris (POPL 2022).
- **No external I/O observations:** Program observations are restricted to value
  termination, silent divergence (`inftau`), and stuck/UB.
- **Stack indexing reversal:** The paper indexes stacks bottom-first (`0` = bottom);
  both Coq (`popl20`) and Silmaril's `#5644` slice store stacks top-first (`0` = top).
- **Miri drift:** Living Miri has evolved past POPL 2020 (e.g., `SharedReadWrite`
  unique/raw tagging refinements, wildcard provenance for int-to-ptr casts, `Unique`
  protector refinements).

---

## Matrix 3: Tree Borrows (PLDI 2025)

### Formal definitions

| Paper concept and location | Coq/Rocq artifact (Zenodo `15002703` / `simuliris` `theories/tree_borrows/`) | Lean status on `main` |
| --- | --- | --- |
| Borrow tree & relatedness (`Parent`/`Child` = local vs `Foreign` = cousin/unrelated; `rel_dec`) (§2.1) | `tree.v`, `bor_semantics.v` (`rel_dec`, `parent_child_in`, unit tests lines 1000–1038) | **Fragment in Lean**: `Silmaril.Semantics.Rust.TreeBorrows.Defs` represents `Tag := List Nat` (path from `Tag.root`) and proves `accessRelation_eq_local_iff` (`node <+: via`). |
| Permission state machine (unprotected & interior mutability): `Reserved`, `ReservedIM`, `Unique` (called `Active` in Coq!), `Frozen`, `Disabled`, error `E` (§2.2–§2.4 Fig. 1) | `lang_base.v` (`Inductive permission := Reserved (confl:res_conflicted) \| ReservedIM \| Active \| Frozen \| Disabled`), `bor_semantics.v` (`apply_access_perm_inner`) | **Fragment in Lean**: `Permission` (`reserved`, `unique`, `frozen`, `disabled`) and `transition` cover the 16 unprotected non-IM edges; `transition_eq_none_iff` characterizes the `E` edges. `ReservedIM` and `Conflicted` absent. |
| Protectors (`ProtStrong`, `ProtWeak`), protected state machine with `Reserved (conflicted)` (§3.1 Fig. 2) | `lang_base.v` (`prot_strong`, `protector`), `bor_semantics.v` (`apply_access_perm_inner`) | **Not checked in Lean** |
| Lazy range initialization (`init_status`: initialized vs uninitialized bytes outside initial pointee range) & `apply_access_perm` (§3.2) | `lang_base.v` (`lazy_permission`), `bor_semantics.v` (`apply_access_perm`, `item_apply_access`, `tree_apply_access`, `trees_apply_access`) | **Not checked in Lean** |
| Retags (`create_child`, implicit read on retag) & protector-end implicit accesses (`tree_get_all_protected_tags_initialized_locs`, `tree_access_all_protected_initialized`) (§3.2) | `bor_semantics.v` (lines 780–900, `retag`, `bor_step`), `memory_deallocate` | **Fragment in Lean**: `State.step (.retag parent kind)` inserts fresh child and applies implicit read on the single byte; no protectors, no protector-end access, no `ReservedIM`, no deallocation. |
| Concurrent borrow calculus & Simuliris language instantiation (`locations.v`, `expr_semantics.v`, `parallel_subst.v`, `lang.v`) (§5) | `locations.v`, `lang_base.v`, `expr_semantics.v`, `parallel_subst.v`, `lang.v` | **Not checked in Lean** |
| Contextual refinement `ctx_ref e_t e_s` / whole-program refinement `prog_ref p_t p_s` and logical relation `log_rel` (§5) | `behavior.v`, `wf.v`, `logical_state.v`, `tkmap_view.v`, `trees_equal/*` (14 files, including `perm_eq_up_to_C`, `pseudo_conflicted`, `trees_equal_remove_call`) | **Not checked in Lean** |
| Sequential finite-step equivalence (`eventually_equal`, `no_termination_within`) for adjacent read-read reordering (§5 Example 18) | `read_read_reorder/equivalence_def.v` | **Not checked in Lean** |

### Principal results

| Result & location | Precise statement and assumptions | Coq/Rocq artifact & proof dependencies | Lean status |
| --- | --- | --- | --- |
| **Simuliris adequacy for Tree Borrows** (§5) | `prog_rel_adequacy`: `isat (∀ sborGS, ... ==∗ prog_rel p_t p_s) → prog_ref p_t p_s`. `log_rel_adequacy`: `(∀ sborGS, ⊢ log_rel e_t e_s) → ctx_ref e_t e_s` (for any well-formed context `C` and program `p`, every observable behavior of `C[e_t]` is a behavior of `C[e_s]`). *Assumptions:* Simuliris's global axioms (`constructive_indefinite_description`, `classic`) and well-formedness (`wf.v`: no raw location literals). | `adequacy.v` (`prog_rel_adequacy`, `log_rel_adequacy`), `refl.v`, `log_rel_structural.v`, `trees_equal/*`, `step_laws/*`. Depends on Iris + Simuliris (`slsls_adequacy`, `isat`, ghost maps/views, `trees_equal` simulation invariant). | **Not checked in Lean** |
| **Example 16** (Deleting redundant reads of escaped shared ref, unprotected, §5 ¶1) | Removing a second read of an unprotected `&T` after calling an unknown function `f` (which may receive aliases) is a contextual refinement `ctx_ref` (uses `pseudo_conflicted` in `perm_eq_up_to_C`). | `examples/unprotected/shared_delete_read_escaped.v` (`unprot_shared_delete_read_escaped`), plus coinductive variant `shared_delete_read_escaped_coinductive.v`. | **Not checked in Lean** |
| **Example 17** (Reordering/deleting writes on activated protected `&mut`, §5 ¶2) | Hoisting/eliminating a write through an already-activated, protected `&mut` across unknown code is a contextual refinement `ctx_ref` (crucially uses protector-end implicit accesses and `trees_equal_remove_call`). | `examples/protected/mutable_reorder_write_up_activated_paper.v` (`prot_mutable_reorder_write_up_activated_paper`), plus `mutable_reorder_write_up_activated.v`, `mutable_reorder_write_down_activated.v`. | **Not checked in Lean** |
| **Example 18** (Reordering adjacent reads, §5 ¶4) | `Theorem read_reorder`: for `x1 ≠ x2`, swapping two adjacent reads (`let x1 = *l1 in let x2 = *l2 in erest` vs swapped) satisfies `eventually_equal` within 4 steps for every well-formed state `σ`. *Crucial assumption:* proved **sequentially** directly against operational semantics (does *not* use Simuliris; does not hold in Simuliris's concurrent semantics without data-race UB). | `read_read_reorder/read_reorder.v` (`read_reorder`, `read_reorder_onesided`, `read_example_no_termination`), `low_level.v`, `equivalence_def.v`. Depends only on operational semantics (`bor_semantics.v`, `lang.v`), NOT Iris/Simuliris! | **Not checked in Lean** |
| **Additional mechanized optimizations** (Examples 1, 14, and full suite in `examples/`) | Contextual refinements (`ctx_ref`) for: unprotected mutable read deletion (Ex. 1, `unprot_mutable_delete_read`), protected shared read insertion (Ex. 14, `prot_shared_insert_read` / `unprot_shared_insert_read_coinductive`), protected mutable read hoisting/sinking (`prot_mutable_reorder_read_up` / `down`), protected shared read hoisting/sinking (`prot_shared_reorder_read_up_escaped` / `down_escaped`). | `examples/unprotected/*.v` (3 files) and `examples/protected/*.v` (9 files). Depends on full Simuliris + `trees_equal` + `step_laws`. | **Not checked in Lean** |
| **Miri 30,000-crate Crater evaluation** (§4, Fig. 3) | Running 674,748 tests across 29,990 Rust crates under Miri shows Tree Borrows rejects 54% fewer test cases than Stacked Borrows. | External Miri + Crater logs (`log_output_30000.tar.gz`, `experiment_artifact.tgz`), not mechanized in Coq/Lean. | **Not checked in Lean** |

### Admissions, exclusions, and paper-vs-artifact notes (Tree Borrows)

- **Naming difference:** The PLDI 2025 paper (Figs. 1–2) calls the activated mutable
  state `Unique` (followed by Silmaril's `#5645` slice); the Coq artifact (`lang_base.v`)
  calls it `Active`.
- **Undiscussed artifact features:** `ProtWeak` (for `Box`, allowing deallocation while
  protected) and `memory_deallocate` (UB on deallocating under a strong protector) are
  present in Coq and Miri but omitted from the paper text.
- **No wildcard provenance in Coq:** Integer-to-pointer casts / wildcard provenance are
  outside the Coq borrow calculus (handled separately in Miri `-Zmiri-tree-borrows`).
- **Concurrency caveat on Example 18:** Simuliris's concurrent semantics does not make
  data races UB, so `read_reorder` is proved only for sequential adjacent reads, not as a
  concurrent `ctx_ref`.
- **Optimizations intentionally lost vs Stacked Borrows:** Reordering a write *above* an
  unactivated (`Reserved`) mutable reference (before its first activating write) is
  unsound in Tree Borrows (documented in paper §4.1 / §5 and artifact README).

---

## Proof infrastructure audit: `iris-lean` vs blockers

`lake-manifest.json` pins [`hiloopai/iris-lean`](https://github.com/hiloopai/iris-lean)
at `8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d` (`subDir = "Iris"`), and Silmaril already
uses it for Wasm program logics (`Silmaril/Wasm/Logic/Iris/`). Auditing that pinned tree
reveals what is ready to reuse versus what blocks each paper:

| Mechanism | Status in pinned `iris-lean` (`8b7e85de`) / Silmaril | Papers that require it |
| --- | --- | --- |
| OFEs, COFE solver, CMRAs (`Auth`, `Agree`, `Excl`, `Frac`, `DFrac`, `UFrac`, `View`, `GenMap`, `Heap`, `MonoNat`, `ReservationMap`, `DynReservationMap`) | **Available** in `Iris/Algebra/*` | RustBelt (full), Stacked Borrows (CMRAs only), Tree Borrows (full) |
| Step-indexed `UPred`/`IProp`, BI/Sbi, `BigOp`, `LaterCredits`, `Invariants`, `CInvariants` (cancelable invariants), `NaInvariants`, `FUpd`, `SavedProp`, `GhostMap`/`GhostVar` | **Available** in `Iris/BI/*`, `Iris/Instances/Lib/*` | RustBelt, Tree Borrows (NOT needed for Stacked Borrows POPL 2020) |
| Generic Iris `ProgramLogic` (`Language`, `EctxLanguage`, `EctxiLanguage`, `WeakestPre`, `Adequacy`, `ThreadPool`) + Iris Proof Mode (`iIntro`, `iApply`, `iFrame`, `iInv`, `iLoeb`, `iMod`, etc.) | **Available** in `Iris/ProgramLogic/*`, `Iris/ProofMode/*` | RustBelt, Tree Borrows |
| **RustBelt Lifetime Logic (`lft`)** (full borrows, lifetime tokens/inclusion/intersection, fractured borrows, non-atomic persistent borrows, borrow splitting/reborrowing) | **Missing (blocker)** — must be ported atop `Iris/Instances/Lib/{CInvariants,NaInvariants,SavedProp,Invariants}` and `ReservationMap`/`Frac` | RustBelt (§5–§7) |
| **Coinductive simulation framework (`behave` GFP, `sim_local_body`, `sim_prog_sim_classical`)** | **Missing (blocker)** — needs greatest fixpoint over behaviors (Lean/Mathlib `OrderHom.gfp` or inductive/coinductive step-indexed/Knaster-Tarski GFP) + CMRA-indexed local simulation; `Classical.em` already discharges `stuck_decidable` under repository axioms | Stacked Borrows (§7.2, Ex. 1–3) |
| **Simuliris (`slsls`, `sim`, `slsls_adequacy`, `isat`, stuttering concurrent local simulation)** | **Missing (major blocker)** — not in `iris-lean`; requires porting Simuliris's core logic layer (`simuliris/theories/logic/` and `simulation/`) | Tree Borrows (§5 Ex. 1, 14, 16, 17 — NOT needed for Ex. 18!) |
| **`trees_equal` simulation invariant** (`perm_eq_up_to_C`, `pseudo_conflicted`, `trees_equal_remove_call`, transitivity; 14 Coq files) | **Missing (deepest TB proof-engineering blocker)** — intricate case analysis over tree relations, lazy init, and asymmetric protectors | Tree Borrows (§5 Ex. 16, 17, protected suite) |
| **Block-based CompCert memory + parallel substitution** (`locations.v`, `parallel_subst.v`, `bor_step`) | **Missing (shared SB/TB language blocker)** — cleanly separable from Iris/Simuliris | Stacked Borrows (§6), Tree Borrows (§2–§3, §5 Ex. 18) |
| **Silmaril architecture constraints** (`regions.toml`, `module`/`public import`, `--wfail`, axiom policy) | `Semantics` in `regions.toml` currently lists `deps = ["Prelude"]` (external packages like `iris` are permitted, or Iris-heavy theories can live in a dedicated sub-hierarchy respecting `regions.toml` and keeping executable runtimes proof-free). Lean's `Classical.choice` + `propext` match Simuliris's `constructive_indefinite_description` + `classic` without new axioms. | All three |

---

## Dependency-ordered implementation plan

Each paper has its own independent critical path; **Stacked Borrows** and **Tree Borrows**
can share a block-based memory/expression core (`lang_base` / `locations`) once ready,
while **RustBelt** is an independent Iris type-soundness stack. Every stage below is a
small, self-contained, kernel-checked Lean increment (no `sorry`, no new axioms).

### Track A: RustBelt (POPL 2018)

1. **RB-1 (Recommended first checked increment): `λRust` operational semantics & data-race-freedom bridge (`lang.v` + `races.v` core).**
   - Formalize `λRust` syntax, `lock_state` (`RSt n`/`WSt`), `head_step` (with two-step `Na1Ord`/`Na2Ord` accesses, `ScOrd`, `CAS`, `Alloc`/`Free`, `Fork`), and instantiate `iris-lean`'s `EctxiLanguage`.
   - Prove `safe_nonracing` and `adequate_nonracing`: WP adequacy implies `nonracing_threadpool`.
   - *Why first:* Zero dependency on lifetime logic or semantic types; directly exercises `iris-lean`'s existing `EctxiLanguage` + `Adequacy`, and gives an immediate, meaningful kernel-checked theorem (Theorem 7.2's operational DRF half).
2. **RB-2: Core Lifetime Logic (`lifetime/model/*` + `lifetime_sig.v`).**
   - Port `lft_tok`, `lft_dead`, `lft_incl`, `lft_intersect`, `bor`, `bor_create`, `bor_acc_strong`, `bor_sep`, `rebor` atop `iris-lean`'s `CInvariants`, `SavedProp`, `ReservationMap`, and `Frac`.
   - Seal behind a clean Lean structure/header (`Defs.lean` / `Thms.lean`).
3. **RB-3: Fractured and non-atomic persistent borrows (`frac_borrow.v`, `na_borrow.v`).**
   - Port `&frac{κ}P` and `&na{κ, p}P` with `[Na : t]` thread tokens atop `iris-lean`'s `NaInvariants`.
4. **RB-4: Semantic types & fundamental theorem core (`typing/{type,programs,own,int,uniq_bor,shr_bor,borrow,function,cont}.v`).**
   - Define `ty_own`/`ty_shr`, semantic typing judgments, and prove core rules of Theorem 7.1, plus `type_soundness_closed` (Theorem 7.2).
5. **RB-5: Unsafe standard library verifications (`typing/lib/*`).**
   - Start with `Cell<T>` (lifting `#5646` from a standalone sequential model to a real `λRust` + `na_borrow` proof of `!Sync` interior mutability), then `mem::swap`, `RefCell`, `Rc`, `Mutex`, `Arc`, `RwLock`, `spawn`/`join`.

### Track B: Stacked Borrows (POPL 2020)

1. **SB-1 (Recommended first checked increment): Complete single-location Stacked Borrows state machine (Fig. 3 + Fig. 4).**
   - Extend `Silmaril.Semantics.Rust.StackedBorrows` (`#5644`) with: `Permission` (`Unique`, `SharedRW`, `SharedRO`, `Disabled`), `Tag` (`Tagged Nat | Untagged`), `AccessKind` (`Read | Write`), `Protector` (`Option CallId`) + active `CallId` set, `Dealloc`, and `RetagKind` (`Default`, `FnEntry`, `TwoPhase`, `Raw`) + `UnsafeCell` freeze sensitivity.
   - Prove the exact characterizations of `access1`, `dealloc1`, `grant`, `reborrow`, and `retag` (including protector preservation: no active protected item is popped or invalidated by any non-UB access or dealloc) and add `rfl`/`decide` counterexample regressions for paper Examples 1, 2, 2-down, and 3-down.
   - *Why first:* Purely first-order, zero Iris/coinduction dependency, directly closes the entire §6 operational specification gap for one location, and builds the exact lemmas needed for multi-location `bor_step`.
2. **SB-2: Multi-byte block memory & full sequential calculus (`lang_base`, `expr_semantics`, `bor_step`, `steps_wf`).**
   - Lift `access1`/`retag`/`dealloc1` to multi-byte blocks (`for_each`, `memory_read`, `memory_written`, `memory_deallocated`), add call-ID stack (`InitCall`/`EndCall`), and prove state well-formedness preservation (`steps_wf`).
3. **SB-3: Coinductive behaviors & CMRA-indexed local simulation (`sim/{behavior,cmra,invariant,local,global,adequacy,program,refl}.v`).**
   - Define `behave` via Mathlib `OrderHom.gfp`, instantiate the `Res` CMRA using `iris-lean`'s `Iris.Algebra` (no Iris logic or step-indexing!), prove `sim_prog_sim_classical` (using `Classical.em` for `stuck_decidable`) and `sim_mod_funs_refl`.
4. **SB-4: Principal optimization proofs (`opt/{ex1,ex2,ex2_down,ex3_down}.v`).**
   - Prove `ex1` first (unprotected `&mut` read hoisting), then `ex2` (`SharedRO`), then `ex2_down` and `ex3_down` (protected references).

### Track C: Tree Borrows (PLDI 2025)

1. **TB-1 (Recommended first checked increment): Complete single-byte Tree Borrows state machine (Fig. 1 + Fig. 2 + §3.2) + operational preservation lemmas.**
   - Extend `Silmaril.Semantics.Rust.TreeBorrows` (`#5645`) with `Reserved (conflicted : Bool)`, `ReservedIM`, `Protector` (`Option (CallId × ProtStrength)`), `InitStatus` (lazy initialization), `apply_access_perm`, protector-end implicit accesses (`tree_access_all_protected_initialized`), and deallocation-under-protector UB.
   - Prove full transition-table characterizations (including: a protected initialized node never transitions to `Disabled` without triggering `E`, and `ReservedIM` survives foreign writes) plus kernel-checked regressions for paper Examples 1, 7, 8, 14, 16, 17, 18.
   - *Why first:* Purely first-order, zero Simuliris dependency, completes the full §2–§3 transition semantics (matching `bor_semantics.v`), and unlocks TB-2 immediately.
2. **TB-2: Multi-byte borrow trees & sequential operational semantics + Example 18 (`read_reorder`).**
   - Lift the tree state machine to multi-byte allocations (`locations.v`, `bor_step`, `steps_wf`), and port `read_read_reorder/{equivalence_def,low_level,read_reorder}.v` to prove **Theorem `read_reorder` (Example 18)** directly against the operational semantics.
   - *Key strategic win:* Delivers a **complete principal theorem of PLDI 2025 in Lean** *without* waiting for Simuliris or `trees_equal`!
3. **TB-3: Port Simuliris core (`slsls`, `sim`, `slsls_adequacy`) atop `iris-lean`.**
   - Build the reusable Iris-based stuttering local simulation framework (`simuliris/theories/{logic,simulation}/`).
4. **TB-4: `trees_equal` simulation invariant & Tree Borrows program logic (`trees_equal/*`, `logical_state.v`, `step_laws/*`, `adequacy.v`).**
   - Port `perm_eq_up_to_C` (including `pseudo_conflicted`), `trees_equal_preserved_by_access`, `trees_equal_remove_call`, `log_rel_adequacy`, and `refl`.
5. **TB-5: Principal contextual-refinement proofs (`examples/*`).**
   - Stage in order of difficulty: `unprot_mutable_delete_read` (Ex. 1) → `unprot_shared_delete_read_escaped` (Ex. 16) → `prot_shared_insert_read` (Ex. 14) → `prot_mutable_reorder_write_up_activated_paper` (Ex. 17) → remaining protected read/write reorderings.
