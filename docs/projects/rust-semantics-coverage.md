# Rust semantics citation-to-Lean coverage and implementation plan

The baseline is `main` at `81153def1894d46c82eb149fa0fdbf29b2a8ef4b` (2026-11-30).
This document maps three foundational Rust semantics papers—**RustBelt** (POPL 2018),
**Stacked Borrows** (POPL 2020), and **Tree Borrows** (PLDI 2025)—against their
authoritative papers, supplements, Coq/Rocq mechanizations, and living Miri
implementations, audits what is currently checked in Lean on `main`, and lays out a
dependency-ordered implementation plan with staged, tractable, kernel-checked increments.
[Main snapshot](https://github.com/hiloopai/silmaril-lean/tree/81153def1894d46c82eb149fa0fdbf29b2a8ef4b)

**Scope and coordination boundary.** This document is a documentation-only audit and
plan. It does not modify shared Lean code and does not claim ownership of cross-model
relationships, shared RVSDG/action-script adapters, or concrete Rust/MIR syntax. Those
interfaces sit in parent scope alongside the landed typed-import institution (`#5650`),
typed state-threaded RVSDG action scripts (`#5655`), nested mutable reborrow trace
agreement (`#5697`), single-cell Rust source borrow lowering (`#5754`), three-model
ordinary shared-read agreement (`#5770`), typed RVSDG Rust paper-import execution
(`#5779`), and direct Rust `Cell` source lowering (`#5784`). External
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

The following verified slices are merged into `main` at
`81153def1894d46c82eb149fa0fdbf29b2a8ef4b`.

| PR | Status (merge commit) | Lean modules / docs | What is actually checked in Lean |
| --- | --- | --- | --- |
| `#5646` | Merged | [`Silmaril/Semantics/Rust/RustBelt/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/RustBelt/Tests.lean), [`Proofs/.../Cell.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Cell.lean) | Standalone sequential `Cell<i32>` vs ordinary shared `BitVec 32` store (`step`, `run`, `AdmittedTrace`). Proves `step_preserves_ordinary` and `admittedTrace_preserves_ordinary`; concrete `rfl` tests cover the §2.5.1 aliased `Cell` `set`/`get` scenario and all 5 fault cases. No `λRust`, no Iris, no concurrency, no lifetimes. |
| `#5755` | Merged (`5133d509b`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/RustBelt/Operational/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Operational/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Operational/Thms.lean), [`Iris/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Operational/Iris/Defs.lean), [`Iris/Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Operational/Iris/Thms.lean), [`Checks.lean`](../../Silmaril/Semantics/Rust/RustBelt/Operational/Checks.lean), [`Proofs/.../Races.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Operational/Races.lean), [`Proofs/.../Iris.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Operational/Iris.lean) | Resolved-operand, literal-valued `λRust` memory and race fragment (`Location`, `Literal`, `LockState` = `rst n`/`wst`, `Heap`, `initMem`/`freeMem`, `LitEq`/`LitNe`, `Order` = `sc`/`na1`/`na2`, `HeadStep`, `NonracingThreadpool`) plus `Iris.ProgramLogic.Language` instance `irisLanguage`. Proves `safe_nonracing`, `safe_reachable_nonracing`, `iris_reaches_iff`, and `adequate_nonracing` (Iris `.NotStuck` adequacy implies every reachable threadpool is nonracing). Excludes CPS functions, substitution, pure computations, nonempty evaluation contexts, the `λRust` heap interpretation (`adequacy.v`), lifetime logic, and semantic typing. |
| `#5828` | Merged (`c31cc72b3`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/RustBelt/CPS/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/CPS/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/CPS/Thms.lean), [`Checks.lean`](../../Silmaril/Semantics/Rust/RustBelt/CPS/Checks.lean), [`Proofs/.../CPS/Binding.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/CPS/Binding.lean), [`Proofs/.../CPS/Contexts.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/CPS/Contexts.lean) | POPL 2018 `λRust` core CPS syntax (`Binder`, `BinOp`, `Expr`, `Value`, derived `funRec`/`letIn`/`letCont`), closedness (`isClosed`/`Closed`), capture-avoiding substitution on closed values (`subst`, `substBinder`, `substList`, `substValues`), `ControlStep` (`BetaS` and `CaseS` only), and `ectxi_language`-style evaluation context frames (`ContextItem`, `Context`, `Context.fill`). Proves `closed_weaken`, `subst_eq_self_of_closed`, `closed_subst`, `toValue_toExpr`, `toExpr_of_toValue`, `Value.closed`, `closed_of_toValue`, `substList_isSome`, `closed_substList`, `controlStep_preserves_closed`, `fillItem_injective`, `fillItem_noValue_injective`, and `fillItem_toValue`, plus regression checks. Does *not* yet combine `ControlStep` with `#5755`'s memory/race rules into a full `HeadStep` or `EctxiLanguage` instance, nor prove `lrust_adequacy` or semantic typing. |
| `#5792` | Merged (`8c41a0d9b`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Thms.lean), [`Proofs/.../Lifetime/Tokens.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Lifetime/Tokens.lean) | Iris atomic lifetime tokens and atomic death (`AtomicLft`, `Lft` as multiset `ListPerm AtomicLft`, `static`, `lft_intersect`, `AtomicState` = `alive q`/`dead`, `lft_tok`, `lft_dead`, `atomic_ctx` under `mgmtN`). Proves `atomic_alloc_update`, `atomic_end_update`, `Fractional`/`AsFractional`/`Timeless` for `lft_tok`, `Persistent`/`Timeless` for `lft_dead`, `lft_tok_sep`, `lft_dead_or`, `lft_tok_dead`, `lft_tok_static`, `lft_dead_static`, `atomic_ctx_init`, and `atomic_lft_create`. Atomic authority only; no intersection registry, borrows, or lifetime termination pass. |
| `#5813` | Merged (`43d6825b0`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Thms.lean), [`Proofs/.../Lifetime/Registry.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Lifetime/Registry.lean) | Standalone conditional intersection registry under `intersectionN` (disjoint from `mgmtN`; artifact combines both authorities in `mgmtN`): `IntersectionNames`, `IntersectionMap`, `intersection_kill_set`, `own_intersections`, `intersection_registered`, `intersection_entries`, `intersection_ctx`. Proves `intersectionN_disjoint_mgmtN`, `intersectionKey_spec`, `intersection_registered_agree`, `intersection_lookup`, `intersection_insert`, `intersection_ctx_init`, `intersection_register`, `intersection_lookup_acc`, `intersection_kill_set_lookup`, and conditional `intersection_process_affected` (parameterized by a caller-supplied per-entry mask-`E` transition). Does *not* instantiate borrow/inheritance transitions or multi-entry dependency order. |
| `#5851` | Merged (`a569d6b43`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Thms.lean), [`Proofs/.../Lifetime/Entries.lean`](../../Silmaril/Proofs/Semantics/Rust/RustBelt/Lifetime/Entries.lean) | Concrete intersection entry resources and local one-entry kill (`lft_strict`, `borN`, `inhN`, `BorrowState`, `to_borrow_map`, `inheritance_flags`, `count_ticket`, `borrow_accounting`, `entry_borrow_dead`, `entry_inheritance`, `entry_alive` with local death continuation, `entry_dead`, `lifetime_entry`). Proves `lft_strict_size`, `lft_strict_wf`, `intersection_kill_set_upward`, `count_ticket_issue`, `count_ticket_bound`, `entry_inheritance_fill`, `lifetime_registry_init`, `lifetime_entry_init`, `lifetime_entry_register`, and `lifetime_entry_kill` (kills one undelayed entry given zero count authorities `K` for all strictly larger registered intersections). Does *not* prove full multi-entry lifetime termination (`lft_kill`), `lft_vs_go` threading registry/strict-subintersection state, `lft_incl`, full borrow rules, or fractured/non-atomic borrows. |
| `#5644` | Merged | [`Silmaril/Semantics/Rust/StackedBorrows/Defs.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/Tests.lean), [`Proofs/.../Write.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/Write.lean) | Earlier single-location, `Unique`-only, unprotected borrow stack (`writeStack`, `step`, `run`, `AdmittedTrace`). Proves `step_write_of_split`, `step_write_of_not_mem`, `step_retag_of_split`, `step_retag_of_not_mem`; `rfl`/`decide` trace tests. Superseded for full POPL 2020 single-location rules by `#5750` below. |
| `#5750` | Merged (`4640765b1`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/StackedBorrows/POPL20/Defs.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Tests.lean), [`Proofs/.../POPL20/Access.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/POPL20/Access.lean) | Complete one-location POPL 2020 borrow-stack operations (top-first list matching Coq `bor_semantics.v`): all four permissions (`unique`, `sharedRW`, `sharedRO`, `disabled`), `tagged`/`untagged`, `read`/`write`, active `CallId` protectors, `dealloc1`, `grant`, `reborrow1` (freeze-sensitive / two-phase), `retag1` (`default`/`fnEntry`/`twoPhase`/`raw`). Proves `findGranting_eq_some_iff`, `splitWrite_eq_some_iff`, `access1_eq_some_iff`, `access1_preserves_protected`, `dealloc1_eq_some_iff`, `grant_eq_some_iff`, `reborrow1_eq_some_iff`, `retag1_eq_some_iff`, plus `rfl` regressions for paper Examples 1, 2, 2-down. Single-location borrow metadata only; multi-byte ranges and typed retagging follow in `#5807` and `#5845`. |
| `#5807` | Merged (`a21f11b72`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/StackedBorrows/POPL20/Memory/Defs.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Memory/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Memory/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Memory/Tests.lean), [`Proofs/.../POPL20/Memory.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/POPL20/Memory.lean), [`Proofs/.../POPL20/Heap.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/POPL20/Heap.lean) | POPL 2020 finite block/range borrow memory and scalar heap (`Block`, `Location`, `Location.range`, `Scalar`, `Value`, `Heap`, `Stacks`, `Memory`, `forEach`, `memoryAccess`, `memoryDeallocated`, `reborrowRange`, `readMem`, `writeMem`, `freeMem`, `heapBlockExact`, `copyRange`, `writeRange`, `freeRange`). Proves `forEach_succeeds_iff`, `forEach_eq_some_iff`, `memoryAccess_eq_some_iff`, `memoryAccess_succeeds_iff`, `memoryAccess_preserves_protected`, `memoryAccess_stack_invariants`, `memoryDeallocated_eq_some_iff`, `reborrowRange_eq_some_iff`, `readMem_eq_some_iff`, `heapRangeDefined_iff`, `heapBlockExact_iff`, `writeMem_inside`/`writeMem_outside`, `freeMem_lookup`, `copyRange_eq_some_iff`, `writeRange_eq_some_iff`, and `freeRange_eq_some_iff`, plus `#guard` tests. Excludes allocation/call lifecycle (`Alloc`/`InitCall`/`EndCall`), expression semantics, `steps_wf`, and whole-program simulation. |
| `#5845` | Merged (`e0f6f5777`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/StackedBorrows/POPL20/Retag/Defs.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Retag/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Retag/Thms.lean), [`Tests.lean`](../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Retag/Tests.lean), [`Proofs/.../POPL20/Retag.lean`](../../Silmaril/Proofs/Semantics/Rust/StackedBorrows/POPL20/Retag.lean) | POPL 2020 typed freeze-sensitive layout traversal and retagging (`PointeeType` = `fixedSize`/`reference`/`unsafeCell`/`union`/`product`/`sum`, `size`, `isFreeze`, `FreezeRun`, `visitFreezeSensitive`, `reborrowTyped`, `ReborrowPointwise`, `retagTyped`, `retagMemory`, including zero-sized short-circuits, raw/two-phase/fnEntry rules, and call-stack head check). Proves `freezeRuns_size`, `reborrowRuns_size`, `reborrowTyped_eq_some_iff`, `reborrowTyped_succeeds_iff`, `reborrowTyped_zero`, `retagTyped_eq_some_iff`, `retagMemory_eq_some_iff`, `retagTyped_at`, and `retagTyped_outside`, plus `#guard` tests. Excludes expression semantics, allocation/call lifecycle, `steps_wf`, and whole-program simulation. |
| `#5645` | Merged | [`Silmaril/Semantics/Rust/TreeBorrows/Defs.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Thms.lean), [`Checks.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/Checks.lean) | Earlier single-byte (`UInt8`) unprotected, non-interior-mutable tree (`accessRelation_eq_local_iff`, `transition_eq_none_iff`; 10 `#guard` checks covering §2.2 Examples 7–8 and implicit-read freezing). Superseded for full PLDI 2025 single-byte permission rules by `#5761` below. |
| `#5761` | Merged (`467819247`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Defs.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Defs.lean), [`Thms.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Thms.lean), [`Checks.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Checks.lean), [`Proofs/.../PLDI25/Access.lean`](../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Access.lean) | Complete one-byte PLDI 2025 permission/access/retag/protector-end/dealloc core (`Relation`, `Permission` = `reserved conflicted`/`reservedIM`/`active`/`frozen`/`disabled`, `InitStatus` = `lazy`/`initialized`, `LazyPermission.WellFormed`, `Protector` with `weak`/`strong`, `applyAccessPermInner`, `applyAccessPerm`, `Tree.applyAccess`, `Tree.accessNonChildren`, `Tree.retag`, `Tree.protectorEndAccesses`, `Tree.endCall`, `Tree.checkDeallocate`). Proves `accessRelation_isLocal_iff`, `accessRelation_isFromAncestor_iff`, `applyAccessPermInner_eq_none_iff`, `applyAccessPerm_eq_some_iff`, `applyAccessPerm_eq_none_iff`, `applyAccessPerm_preserves_wellFormed`, `applyAccessPerm_read_commutes`, `applyAccessPerm_read_persistent`, `applyAccessPerm_read_failure_iff`, `Tree.applyAccess_preserves_metadata`, and `Tree.read_commutes`, plus `#guard` checks. One-byte permission tree only; multi-byte sequential read reordering follows in `#5805`. |
| `#5805` | Merged (`ad0600d6b`, CI `lean / check on prove` passed) | [`Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Range/Defs.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Range/Defs.lean), [`Range/Thms.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Range/Thms.lean), [`Sequential/Defs.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Sequential/Defs.lean), [`Sequential/Thms.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Sequential/Thms.lean), [`Sequential/Checks.lean`](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Sequential/Checks.lean), [`Proofs/.../PLDI25/Range.lean`](../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Range.lean), [`Proofs/.../PLDI25/Sequential.lean`](../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Sequential.lean) | Abstract per-offset `Forest` + sequential copy/bind model of PLDI 2025 Example 19 (`Place`, `Scalar`, `Heap`, `Forest`, `Forest.Coherent`, `Forest.ReadWellFormed`, `AddressedState.copy`, `Expr`, `Result`, `Step other`, `Steps`, `NoTerminationWithin`, `EventuallyEqualAt`, `EventuallyEqual`, `adjacentReads`). Proves `Forest.read_commutes`, `Forest.read_failure_iff`, `AddressedState.copy_failure_iff`, `AddressedState.copy_commutes`, `adjacentReads_four_steps_iff`, `adjacentReads_can_finish_iff`, `read_reorder_four`, and `read_reorder` (4-step `EventuallyEqual` for `x ≠ y` over any `ReadWellFormed` state and any non-copy/let `other : StepRelation`, including matched failure when either copy faults without requiring initial admissibility), plus regression checks. Uses per-offset path-tagged `Forest` and abstract `other : StepRelation`: does *not* establish full sparse per-node / numeric-tag Rocq correspondence (`locations.v`/`tree.v`/`bor_step`) or concurrent Simuliris/`trees_equal`. |
| `#5650`, `#5655`, `#5697`, `#5754`, `#5770`, `#5779`, `#5784` | Merged (parent / adjacent scope) | [`Silmaril/SSA/RVSDG/Institution/Imports/*`](../../Silmaril/SSA/RVSDG/Institution/Imports/Defs.lean), [`Silmaril/SSA/RVSDG/ActionScript/*`](../../Silmaril/SSA/RVSDG/ActionScript/Defs.lean), [`Silmaril/Semantics/Rust/BorrowRelation/*`](../../Silmaril/Semantics/Rust/BorrowRelation/Defs.lean), [`Silmaril/Languages/Rust/BorrowLowering/*`](../../Silmaril/Languages/Rust/BorrowLowering/Defs.lean), [`Silmaril/Languages/Rust/PaperImports/*`](../../Silmaril/Languages/Rust/PaperImports/Examples.lean), [`Silmaril/Languages/Rust/CellLowering/*`](../../Silmaril/Languages/Rust/CellLowering/Defs.lean) | Named-import RVSDG institution (`#5650`), monadic RVSDG action-script lowering (`#5655`, `6fecac465`), nested mutable reborrow trace relation (`#5697`, `b92c5430b`), single-cell Rust source borrow lowering (`#5754`, `e87daaebc`), three-model ordinary shared-read agreement (`#5770`, `48a90785e`), typed RVSDG Rust paper-import execution (`#5779`, `856f3445e`), and direct Rust `Cell` source lowering (`#5784`, `dc0fa1c61`). Parent/adjacent scope; not owned here. |

---

## Matrix 1: RustBelt (POPL 2018)

### Formal definitions

| Paper concept and location | Coq artifact (`lambda-rust` `popl18`) | Lean status on `main` |
| --- | --- | --- |
| `λRust` CPS syntax: values, paths, instructions, function bodies, continuations (§3.1) | `theories/lang/lang.v` (`expr`, `val`, `order`, `base_lit`) | **Verified in Lean (core syntax, closedness, substitution, context frames)**: `Silmaril.Semantics.Rust.RustBelt.CPS` (`#5828`) defines `Binder`, `BinOp`, `Expr`, `Value`, derived CPS forms (`funRec`, `letIn`, `letCont`), `isClosed`/`Closed`, `subst`/`substList`/`substValues`, and `ContextItem`/`Context.fill`, proving `closed_weaken`, `subst_eq_self_of_closed`, `closed_subst`, `substList_isSome`, `closed_substList`, `fillItem_injective`, `fillItem_noValue_injective`, and `fillItem_toValue`. |
| Operational semantics & heap with two-step non-atomic accesses (`Na1Ord`/`Na2Ord`), `ScOrd` atomics, `CAS`, `Alloc`/`Free`, `Fork`, and lock states `RSt n` / `WSt` (§3.2) | `theories/lang/lang.v`, `heap.v`, `lifting.v` (`head_step`, `lock_state`) | **Fragment in Lean**: `Silmaril.Semantics.Rust.RustBelt.Operational` (`#5755`) mechanizes the resolved-operand, literal-valued `HeadStep`, `LockState`, `Heap`, `initMem`/`freeMem`, `LitEq`/`LitNe`, and `Iris.ProgramLogic.Language` instance `irisLanguage`; `CPS` (`#5828`) adds `ControlStep` (`BetaS`, `CaseS`, `controlStep_preserves_closed`) and evaluation context frames (`ContextItem`). Combining `ControlStep` with memory/`BinOp` rules into a unified `HeadStep` and `EctxiLanguage` instance, and the `λRust` heap interpretation (`heap.v`/`lifting.v`/`adequacy.v`), remain **Not checked in Lean**. |
| Data-race predicate: `next_access_head`, `next_accesses_threadpool`, `nonracing_threadpool` (§3.2, §7) | `theories/lang/races.v` | **Fragment in Lean**: `NonracingThreadpool` and `safe_nonracing` / `safe_reachable_nonracing` / `adequate_nonracing` (`#5755`) are proved for the resolved-operand fragment (without nonempty evaluation contexts). |
| Syntactic typing judgments (`Γ \| E; L \| T₁ ⊢ I ⊢ x. T₂`, `Γ \| E; L \| K; T ⊢ F`) and rules (Figs. 1–2, §3.3) | *Omitted as a syntactic inductive in Coq*: each rule is proved directly as a semantic typing lemma in `theories/typing/*.v` (see README table) | **Not checked in Lean** |
| Semantic domain of types (`type`: size, `ty_own`, `ty_shr`, `ty_shr_mono`, `ty_own_size`, `Copy`/`Send`/`Sync`) (§4.1–§4.3) | `theories/typing/type.v`, `base.v`, `own.v`, `uniq_bor.v`, `shr_bor.v`, `product.v`, `sum.v`, `function.v`, `cont.v`, `uninit.v`, `int.v`, `bool.v` | **Not checked in Lean** |
| Lifetime logic: full borrows `&{κ}P`, lifetime tokens `q.[κ]`, dead lifetimes `[†κ]`, inclusion `κ ⊑ κ'`, intersection `κ ⊓ κ'`, `static` (§5.1–§5.2, Fig. 4) | `theories/lifetime/lifetime_sig.v`, `lifetime.v`, `model/{definitions,creation,borrow,borrow_sep,reborrow,faking,accessors,primitive}.v` | **Fragment in Lean (atomic tokens/death, conditional registry, concrete one-entry kill; full termination & borrow API open)**: `Silmaril.Semantics.Rust.RustBelt.Lifetime` proves atomic token/death laws (`#5792`: `lft_tok`, `lft_dead`, `atomic_ctx`, `atomic_lft_create`), a standalone conditional intersection registry (`#5813`: `intersection_ctx`, `intersection_register`, `intersection_lookup_acc`, `intersection_kill_set_lookup`, `intersection_process_affected`), and concrete entry resources + local one-entry kill (`#5851`: `entry_alive`/`entry_dead`/`lifetime_entry`, `lft_strict_wf`, `intersection_kill_set_upward`, `count_ticket_issue`/`count_ticket_bound`, `entry_inheritance_fill`, `lifetime_entry_kill`). Combined `mgmtN` authority, `lft_vs_go`, full multi-entry lifetime termination (`lft_kill`), `lft_incl`, and the borrow API (`bor`, `bor_create`, `bor_acc_strong`, `bor_sep`, `rebor`) remain **Not checked in Lean**. |
| Fractured borrows `&frac{κ}P` and non-atomic persistent borrows `&na{κ, p}P` / thread token `[Na : t]` (§5.3 Fig. 5, §6.1 Fig. 6) | `theories/lifetime/frac_borrow.v`, `na_borrow.v`, `at_borrow.v` | **Not checked in Lean** |
| Semantic typing judgments (`⊨ I ⊨`, `⊨ F`) and context interpretations (`⟦E⟧`, `⟦L⟧`, `⟦T⟧`, `⟦K⟧`) (§7) | `theories/typing/programs.v`, `lft_contexts.v`, `type_context.v`, `cont_context.v` | **Not checked in Lean** |
| `Cell<T>` interior mutability model (§2.5.1, §6.1) | `theories/typing/lib/cell.v` (`cell`, `cell_new`, `cell_get`, `cell_set`, `cell_into_inner`) | **Fragment in Lean**: `Silmaril.Semantics.Rust.RustBelt` models sequential `Cell<i32>` vs ordinary shared words with `step_preserves_ordinary` / `admittedTrace_preserves_ordinary` (no lifetimes, no `!Sync` thread-token proof, no `λRust` body). |
| Unsafe standard-library & crate verifications: `Mutex`/`MutexGuard` (§2.5.2, §6.2), `RefCell`/`Ref`/`RefMut`, `Rc`/`Weak`, `Arc`, `RwLock`/guards, `mem::swap`, `thread::spawn`, `join`, `take_mut::take`, `Option`, `panic` | `theories/typing/lib/{mutex/*,refcell/*,rc/*,arc.v,rwlock/*,swap.v,spawn.v,join.v,take_mut.v,option.v,panic.v,diverging_static.v,fake_shared_box.v}` | **Not checked in Lean** |

### Principal results

| Result & location | Precise statement and assumptions | Coq artifact & proof dependencies | Lean status |
| --- | --- | --- | --- |
| **Theorem 7.1** (Fundamental theorem of logical relations, §7 p. 66:29) | For every inference rule of the `λRust` type system (Figs. 1–2 and appendix), replacing `⊢` with semantic typing `⊨` yields a valid Iris theorem. Enables compositional linking of syntactically typed safe code with semantically typed unsafe libraries. *Assumption:* semantic types satisfy the type invariants (`ty_own`, `ty_shr`, `Copy`/`Send`/`Sync` where required) and lifetime contexts satisfy `elctx_interp`/`llctx_interp`. | `theories/typing/*.v` (28+ per-rule semantic lemmas, e.g. `type_let'`, `type_call'`, `type_newlft`, `type_endlft`, `tctx_borrow`, `tctx_reborrow_uniq`, `read_own_copy`, `write_uniq`). Depends on Iris (step-indexed `iProp`, invariants, `na_invariants`, `frac`, `fupd`, IPM) + full `lifetime` logic. | **Not checked in Lean** |
| **Theorem 7.2** (Adequacy / Type soundness & DRF, §7 p. 66:29) | If `main : val` satisfies `∀ `{typeG typeΣ}, typed_val main (fn(∅) → unit)`, then for every reachable configuration `rtc step ([main [exit_cont]], ∅) (t, σ)`: (1) `nonracing_threadpool t σ` (no two threads are simultaneously poised for conflicting accesses where at least one is non-atomic or a `Free`), and (2) `∀ e ∈ t, is_Some (to_val e) ∨ reducible e σ` (no thread is stuck / memory-safe). | `theories/typing/soundness.v` (`type_soundness`, `type_soundness_closed`) + `theories/lang/races.v` (`safe_nonracing`, `adequate_nonracing`) + `theories/lang/adequacy.v` (`lrust_adequacy`). Depends on Iris WP adequacy, `lft_init`, `na_alloc`, `typeΣ` CMRAs. | **Fragment in Lean**: `#5755` proves `safe_nonracing`, `safe_reachable_nonracing`, `iris_reaches_iff`, and `adequate_nonracing` (Iris `.NotStuck` adequacy → `NonracingThreadpool`) on the resolved-operand literal-valued fragment, and `#5828` proves CPS substitution/control/context-frame lemmas. Unified `HeadStep`/`EctxiLanguage`, nonempty-context DRF, `lrust_adequacy` heap interpretation, lifetime logic integration, and `type_soundness` / `type_soundness_closed` remain **Not checked in Lean**. |
| **Lifetime logic soundness** (§5, Figs. 4–5, §6.1 Fig. 6) | Every rule of the lifetime logic (creation, fractional tokens, dead persistence, borrow creation/splitting/shortening/access/reborrowing, lifetime intersection/inclusion, fractured borrows, non-atomic persistent borrows) is sound in Iris over `lftΣ`. | `theories/lifetime/model/*.v`, `lifetime.v`, `frac_borrow.v`, `na_borrow.v`. Depends on Iris cancelable invariants, saved propositions, `frac`/`auth`/reservation CMRAs, step-indexing, later modality. | **Fragment in Lean**: `#5792` proves atomic lifetime token/death laws, `#5813` proves the standalone conditional intersection registry, and `#5851` proves concrete entry resources and local one-entry kill (`lifetime_entry_kill`). Full lifetime termination (`lft_kill` under combined `mgmtN` with `lft_vs_go`), `lft_incl`, full borrow rules (`bor_*`/`rebor`), fractured borrows, and non-atomic persistent borrows remain **Not checked in Lean**. |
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
| Core calculus syntax: values, scalars (`ScPtr l tag`, `ScFnPtr`, `ScInt`, `ScPoison`), places, types (including `UnsafeCell` / freeze sensitivity), expressions, `Retag`, `Call`/`InitCall`/`EndCall` (§6.1, Appendix §1) | `theories/lang/lang_base.v`, `type.v`, `subst_map.v` | **Fragment in Lean (locations, scalars, values, and pointee types; expressions/substitution/call lifecycle open)**: `#5807` defines `Block`, `Location`, `Scalar`, `Value`, `Heap`, `Stacks`, and `Memory`; `#5845` defines `PointeeType` (all 6 constructors), `size`, `isFreeze`, and `FreezeRun`. Places, expressions, substitution (`subst_map.v`), and `Call`/`InitCall`/`EndCall` syntax remain **Not checked in Lean**. |
| Borrow items, tags (`Tagged ptr_id \| Untagged`), permissions (`Unique`, `SharedRW`, `SharedRO`, `Disabled`), protectors (`option call_id`), borrow stacks (§3.1–§3.5, §4.1, §6.1 Fig. 2) | `theories/lang/lang_base.v`, `bor_semantics.v` (top-first list convention, reversing paper's bottom-first convention) | **Verified in Lean (one-location metadata)**: `Silmaril.Semantics.Rust.StackedBorrows.POPL20.Defs` (`#5750`) defines `Tag`, `Permission`, `AccessKind`, `CallId`, `ActiveCalls`, `Item`, `Stack` (top-first, matching Coq `bor_semantics.v`). Earlier `#5644` retains the `Unique`-only unprotected fragment. |
| Access semantics: `Grants`, `FindGranting`, `FindFirstWIncompat`, `Access` (read & write, protector check `check_protector`, disabling `Unique` on read), `MemAccessed` (§6.2 Fig. 3) | `theories/lang/bor_semantics.v` (`grants`, `find_granting`, `find_first_write_incompatible`, `remove_check`, `replace_check`, `access1`, `memory_read`, `memory_written`) | **Verified in Lean (one-location and multi-byte range access)**: `#5750` proves `findGranting_eq_some_iff`, `splitWrite_eq_some_iff`, `access1_eq_some_iff`, and `access1_preserves_protected`; `#5807` lifts to finite block ranges (`forEach`, `memoryAccess`, `readMem`, `writeMem`, `copyRange`, `writeRange`) and proves `forEach_eq_some_iff`, `memoryAccess_eq_some_iff`, `memoryAccess_preserves_protected`, `memoryAccess_stack_invariants`, `copyRange_eq_some_iff`, and `writeRange_eq_some_iff`. |
| Deallocation under active protectors: `Dealloc`, `MemDeallocated` (§4.1, §6.1 Fig. 2) | `theories/lang/bor_semantics.v` (`dealloc1`, `memory_deallocated`) | **Verified in Lean (one-location and multi-byte block deallocation)**: `#5750` proves `dealloc1_eq_some_iff` (write-granting item + no active protector anywhere in stack, including on `Disabled` items); `#5807` lifts to `memoryDeallocated`, `heapBlockExact`, `freeMem`, and `freeRange`, proving `memoryDeallocated_eq_some_iff`, `heapBlockExact_iff`, and `freeRange_eq_some_iff`. |
| Retagging & interior mutability: `GrantTag`, `Reborrow`, `Retag` (`Default`, `FnEntry`, `TwoPhase`, `Raw`), `FrozenIter` / `visit_freeze_sensitive` (§5, §6.3 Fig. 4) | `theories/lang/bor_semantics.v` (`grant`, `reborrow`, `reborrowN`, `retag_ref`, `retag`, `adding_protector`, `visit_freeze_sensitive`, `unsafe_action`) | **Verified in Lean (one-location and typed freeze-sensitive multi-byte retagging)**: `#5750` proves `grant_eq_some_iff`, `reborrow1_eq_some_iff`, and `retag1_eq_some_iff`; `#5807` proves `reborrowRange_eq_some_iff`; `#5845` proves `freezeRuns_size`, `reborrowRuns_size`, `reborrowTyped_eq_some_iff`, `reborrowTyped_zero`, `retagTyped_eq_some_iff`, `retagMemory_eq_some_iff`, `retagTyped_at`, and `retagTyped_outside` (covering `visitFreezeSensitive`, zero-sized short-circuits, raw/two-phase/fnEntry rules, and call-stack head check). |
| Expression + borrow operational semantics (`OS-access`, `OS-retag`, `OS-init-call`, `OS-end-call`, `OS-alloc`, `OS-dealloc`) and state invariants (`steps_wf`) (§6.1 Fig. 2) | `theories/lang/expr_semantics.v`, `bor_semantics.v` (`bor_step`), `lang.v`, `steps_wf.v` | **Not checked in Lean** (`#5807`/`#5845` cover the range/retag memory transitions only; allocation/call lifecycle `Alloc`/`InitCall`/`EndCall`, expression semantics, full `bor_step`, and `steps_wf` remain open). |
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

*Example-number note:* All example numbers below follow the **pinned camera-ready PLDI 2025 PDF** (`2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80`). The Zenodo artifact's `theories/tree_borrows/README.md` uses draft numbering shifted down by one for later examples (camera-ready Examples 15, 17, 18, 19 appear as "14", "16", "17", "18" in that README).

### Formal definitions

| Paper concept and location | Coq/Rocq artifact (Zenodo `15002703` / `simuliris` `theories/tree_borrows/`) | Lean status on `main` |
| --- | --- | --- |
| Borrow tree & relatedness (`Parent`/`Child` = local vs `Foreign` = cousin/unrelated; `rel_dec`) (§2.1) | `tree.v`, `bor_semantics.v` (`rel_dec`, `parent_child_in`, unit tests lines 1000–1038) | **Verified in Lean (path-encoded tree)**: `Silmaril.Semantics.Rust.TreeBorrows.PLDI25` (`#5761`) defines `Relation` (`self`/`descendant`/`ancestor`/`cousin`) and proves `accessRelation_isLocal_iff` and `accessRelation_isFromAncestor_iff` (extending `#5645`'s `accessRelation_eq_local_iff`). |
| Permission state machine (unprotected & interior mutability): `Reserved`, `ReservedIM`, `Unique` (called `Active` in Coq!), `Frozen`, `Disabled`, error `E` (§2.2–§2.4 Fig. 1) | `lang_base.v` (`Inductive permission := Reserved (confl:res_conflicted) \| ReservedIM \| Active \| Frozen \| Disabled`), `bor_semantics.v` (`apply_access_perm_inner`) | **Verified in Lean (one-byte transition table)**: `#5761` defines `Permission` (matching Coq's `active` name), `applyAccessPermInner`, and proves `applyAccessPermInner_eq_none_iff`. |
| Protectors (`ProtStrong`, `ProtWeak`), protected state machine with `Reserved (conflicted)` (§3.1 Fig. 2) | `lang_base.v` (`prot_strong`, `protector`), `bor_semantics.v` (`apply_access_perm_inner`) | **Verified in Lean (one-byte permission & dealloc rules)**: `#5761` defines `Strength` (`weak`/`strong`), `Protector`, `protectorActive`, `strongProtectorActive`, protected `applyAccessPermInner`/`applyAccessPerm`, and `Tree.checkDeallocate`. |
| Lazy range initialization (`init_status`: initialized vs uninitialized bytes outside initial pointee range) & `apply_access_perm` (§3.2) | `lang_base.v` (`lazy_permission`), `bor_semantics.v` (`apply_access_perm`, `item_apply_access`, `tree_apply_access`, `trees_apply_access`) | **Fragment in Lean (one-byte core + per-offset multi-byte reads; sparse/numeric-tag full `bor_step` open)**: `#5761` proves one-byte `applyAccessPerm` / `Tree.applyAccess` / `Tree.read_commutes`; `#5805` lifts reads to a per-offset `Forest` + `Heap` (`Place`, `Forest.Coherent`, `Forest.ReadWellFormed`, `Forest.read`, `AddressedState.copy`, `Forest.read_commutes`, `Forest.read_failure_iff`, `AddressedState.copy_failure_iff`, `AddressedState.copy_commutes`). Full sparse per-node permission maps with numeric tags (`item_apply_access`/`trees_apply_access`) and multi-byte writes remain **Not checked in Lean**. |
| Retags (`create_child`, implicit read on retag) & protector-end implicit accesses (`tree_get_all_protected_tags_initialized_locs`, `tree_access_all_protected_initialized`) (§3.2) | `bor_semantics.v` (lines 780–900, `retag`, `bor_step`), `memory_deallocate` | **Fragment in Lean (one-byte definitions + `#guard` checks)**: `#5761` defines one-byte `Tree.retag`, `Tree.accessNonChildren`, `Tree.protectorEndAccesses`, `Tree.endCall`, and `Tree.checkDeallocate` with `#guard` regressions; general multi-byte sparse/numeric-tag `bor_step` and preservation theorems for `retag`/`endCall`/`checkDeallocate` remain **Not checked in Lean**. |
| Concurrent borrow calculus & Simuliris language instantiation (`locations.v`, `expr_semantics.v`, `parallel_subst.v`, `lang.v`) (§5) | `locations.v`, `lang_base.v`, `expr_semantics.v`, `parallel_subst.v`, `lang.v` | **Not checked in Lean** (concurrent semantics and Simuliris language instantiation remain open; `#5805` covers only the sequential copy/bind boundary over an abstract `other : StepRelation`). |
| Contextual refinement `ctx_ref e_t e_s` / whole-program refinement `prog_ref p_t p_s` and logical relation `log_rel` (§5) | `behavior.v`, `wf.v`, `logical_state.v`, `tkmap_view.v`, `trees_equal/*` (14 files, including `perm_eq_up_to_C`, `pseudo_conflicted`, `trees_equal_remove_call`) | **Not checked in Lean** |
| Sequential finite-step equivalence (`eventually_equal`, `no_termination_within`) for adjacent read-read reordering (§5 Example 19) | `read_read_reorder/equivalence_def.v` | **Fragment in Lean (abstract sequential copy/bind model)**: `#5805` defines `Expr`, `Result`, `Expr.subst`, `Step other`, `Steps`, `NoTerminationWithin`, `IdenticalStatesAfter`, `EventuallyEqualAt`, `EventuallyEqual`, and `adjacentReads` over `AddressedState` (per-offset `Forest`, path-encoded tags, parameterized `other : StepRelation`). Correspondence to Rocq's full `lang.v` `prim_step` and sparse numeric-tag trees remains **Not checked in Lean**. |

### Principal results

| Result & location | Precise statement and assumptions | Coq/Rocq artifact & proof dependencies | Lean status |
| --- | --- | --- | --- |
| **Simuliris adequacy for Tree Borrows** (§5) | `prog_rel_adequacy`: `isat (∀ sborGS, ... ==∗ prog_rel p_t p_s) → prog_ref p_t p_s`. `log_rel_adequacy`: `(∀ sborGS, ⊢ log_rel e_t e_s) → ctx_ref e_t e_s` (for any well-formed context `C` and program `p`, every observable behavior of `C[e_t]` is a behavior of `C[e_s]`). *Assumptions:* Simuliris's global axioms (`constructive_indefinite_description`, `classic`) and well-formedness (`wf.v`: no raw location literals). | `adequacy.v` (`prog_rel_adequacy`, `log_rel_adequacy`), `refl.v`, `log_rel_structural.v`, `trees_equal/*`, `step_laws/*`. Depends on Iris + Simuliris (`slsls_adequacy`, `isat`, ghost maps/views, `trees_equal` simulation invariant). | **Not checked in Lean** |
| **Example 17** (Deleting redundant reads of escaped shared ref, unprotected, §5 ¶1; artifact README label "Example 16") | Removing a second read of an unprotected `&i32` after calling an unknown function `f(x)` (which may receive aliases) is a contextual refinement `ctx_ref` (uses `pseudo_conflicted` in `perm_eq_up_to_C`). | `examples/unprotected/shared_delete_read_escaped.v` (`unprot_shared_delete_read_escaped`), plus coinductive variant `shared_delete_read_escaped_coinductive.v`. | **Not checked in Lean** |
| **Example 18** (Reordering/deleting writes on activated protected `&mut`, §5 ¶2; artifact README label "Example 17") | Hoisting/eliminating a write (`write_opt`) through an already-activated, protected `&mut i32` across unknown code `f`/`g` is a contextual refinement `ctx_ref` (crucially uses protector-end implicit accesses and `trees_equal_remove_call`). | `examples/protected/mutable_reorder_write_up_activated_paper.v` (`prot_mutable_reorder_write_up_activated_paper`), plus `mutable_reorder_write_up_activated.v`, `mutable_reorder_write_down_activated.v`. | **Not checked in Lean** |
| **Example 19** (Reordering adjacent reads, §5 ¶4; artifact README label "Example 18") | `Theorem read_reorder`: for `x1 ≠ x2`, swapping two adjacent reads (`let xv = *x; let yv = *y` vs swapped) satisfies `eventually_equal` within 4 steps for every well-formed state `σ`. *Crucial assumption:* proved **sequentially** directly against operational semantics (does *not* use Simuliris; does not hold in Simuliris's concurrent semantics without data-race UB). | `read_read_reorder/read_reorder.v` (`read_reorder`, `read_reorder_onesided`, `read_example_no_termination`), `low_level.v`, `equivalence_def.v`. Depends only on operational semantics (`bor_semantics.v`, `lang.v`), NOT Iris/Simuliris! | **Fragment in Lean (proved in abstract sequential copy/bind model, including matched failure; full sparse/numeric-tag Rocq correspondence open)**: `#5805` proves `adjacentReads_four_steps_iff`, `adjacentReads_can_finish_iff`, `read_reorder_four`, and `read_reorder` (4-step `EventuallyEqual` for `x ≠ y` over any `ReadWellFormed` `AddressedState`, arbitrary continuation `body`, and arbitrary non-copy/let `other : StepRelation`, covering matched failure when either copy faults without requiring initial admissibility), building on `#5761`'s one-byte commutation lemmas. Full sparse per-node / numeric-tag Rocq correspondence (`locations.v`/`tree.v`/`bor_step`/`lang.v`) and concurrent Simuliris remain **Not checked in Lean**. |
| **Additional mechanized optimizations** (Example 1, Example 15, and full suite in `examples/`) | Contextual refinements (`ctx_ref`) for: unprotected mutable read deletion (Ex. 1 `write_both`, `unprot_mutable_delete_read`), protected shared read insertion before a loop (Ex. 15 `repeat`, artifact README label "Example 14", `prot_shared_insert_read` / `unprot_shared_insert_read_coinductive`), protected mutable read hoisting/sinking (`prot_mutable_reorder_read_up` / `down`), protected shared read hoisting/sinking (`prot_shared_reorder_read_up_escaped` / `down_escaped`). (Note: camera-ready Ex. 14 `read_write` illustrates protected conflicted-state blocking in §3.1; Ex. 16 illustrates a TB-vs-SB difference in §4.1.) | `examples/unprotected/*.v` (3 files) and `examples/protected/*.v` (9 files). Depends on full Simuliris + `trees_equal` + `step_laws`. | **Not checked in Lean** |
| **Miri 30,000-crate Crater evaluation** (§4, Fig. 3) | Running 674,748 tests across 29,990 Rust crates under Miri shows Tree Borrows rejects 54% fewer test cases than Stacked Borrows. | External Miri + Crater logs (`log_output_30000.tar.gz`, `experiment_artifact.tgz`), not mechanized in Coq/Lean. | **Not checked in Lean** |

### Admissions, exclusions, and paper-vs-artifact notes (Tree Borrows)

- **Naming difference:** The PLDI 2025 paper (Figs. 1–2) calls the activated mutable
  state `Unique` (followed by Silmaril's `#5645` slice); both the Coq artifact
  (`lang_base.v`) and Silmaril's `#5761` `PLDI25` module call it `Active`.
- **Draft vs camera-ready example numbering:** The Zenodo artifact `README.md` labels
  camera-ready Examples 15 (`repeat`), 17 (escaped shared read deletion), 18
  (`write_opt`), and 19 (adjacent read-read reordering) as Examples 14, 16, 17, and 18.
- **Undiscussed artifact features:** `ProtWeak` (for `Box`, allowing deallocation while
  protected) and `memory_deallocate` (UB on deallocating under a strong protector) are
  present in Coq, Miri, and Silmaril's `#5761` one-byte core, but omitted from the paper
  text.
- **No wildcard provenance in Coq:** Integer-to-pointer casts / wildcard provenance are
  outside the Coq borrow calculus (handled separately in Miri `-Zmiri-tree-borrows`).
- **Concurrency caveat on Example 19:** Simuliris's concurrent semantics does not make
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
| **RustBelt Lifetime Logic (`lft`)** (full borrows, lifetime tokens/inclusion/intersection, fractured borrows, non-atomic persistent borrows, borrow splitting/reborrowing) | **Partially landed; full termination & borrow API open (blocker)** — `#5792` (atomic tokens/death), `#5813` (conditional intersection registry), and `#5851` (concrete entry resources & local one-entry kill) are checked atop `iris-lean`'s `Invariants`, `Boxes`, `Auth`, `Csum`, `Agree`, and `DisjointLeibnizSet`. Combined `mgmtN` authority, `lft_vs_go`, multi-entry lifetime termination (`lft_kill`), `lft_incl`, full borrow API (`bor_*`/`rebor`), fractured borrows (`frac_borrow`), and non-atomic persistent borrows (`na_borrow`) remain open. | RustBelt (§5–§7) |
| **Coinductive simulation framework (`behave` GFP, `sim_local_body`, `sim_prog_sim_classical`)** | **Missing (blocker)** — needs greatest fixpoint over behaviors (Lean/Mathlib `OrderHom.gfp` or inductive/coinductive step-indexed/Knaster-Tarski GFP) + CMRA-indexed local simulation; `Classical.em` already discharges `stuck_decidable` under repository axioms | Stacked Borrows (§7.2, Ex. 1–3) |
| **Simuliris (`slsls`, `sim`, `slsls_adequacy`, `isat`, stuttering concurrent local simulation)** | **Missing (major blocker)** — not in `iris-lean`; requires porting Simuliris's core logic layer (`simuliris/theories/logic/` and `simulation/`) | Tree Borrows (§5 Ex. 1, 15, 17, 18 — NOT needed for Ex. 19!) |
| **`trees_equal` simulation invariant** (`perm_eq_up_to_C`, `pseudo_conflicted`, `trees_equal_remove_call`, transitivity; 14 Coq files) | **Missing (deepest TB proof-engineering blocker)** — intricate case analysis over tree relations, lazy init, and asymmetric protectors | Tree Borrows (§5 Ex. 17, 18, protected suite) |
| **Block-based CompCert memory + parallel substitution** (`locations.v`, `parallel_subst.v`, `bor_step`) | **Partially landed; full operational lifecycle & sparse TB correspondence open (blocker)** — `#5807`/`#5845` land SB finite block ranges, scalar heap, and typed freeze-sensitive retagging; `#5805` lands TB per-offset `Forest` reads and sequential copy/bind. SB allocation/call lifecycle (`Alloc`/`InitCall`/`EndCall`), `expr_semantics`/`steps_wf`, TB sparse per-node / numeric-tag `bor_step`, and parallel substitution remain open. | Stacked Borrows (§6), Tree Borrows (§2–§3, §5) |
| **Silmaril architecture constraints** (`regions.toml`, `module`/`public import`, `--wfail`, axiom policy) | `Semantics` in `regions.toml` currently lists `deps = ["Prelude"]` (external packages like `iris` are permitted, or Iris-heavy theories can live in a dedicated sub-hierarchy respecting `regions.toml` and keeping executable runtimes proof-free). Lean's `Classical.choice` + `propext` match Simuliris's `constructive_indefinite_description` + `classic` without new axioms. | All three |

---

## Dependency-ordered implementation plan

Each paper has its own independent critical path; **Stacked Borrows** and **Tree Borrows**
can share a block-based memory/expression core (`lang_base` / `locations`) once ready,
while **RustBelt** is an independent Iris type-soundness stack. Every stage below is a
small, self-contained, kernel-checked Lean increment (no `sorry`, no new axioms).

### Track A: RustBelt (POPL 2018)

1. **RB-1a (Landed in `#5755`): Resolved-operand `λRust` memory/race fragment & Iris adequacy bridge.**
   - Checked on `main`: `HeadStep`, `LockState`, `Heap`, `NonracingThreadpool`, `irisLanguage`, `safe_nonracing`, `safe_reachable_nonracing`, `iris_reaches_iff`, and `adequate_nonracing`.
2. **RB-1b (Landed in `#5828`): `λRust` CPS core syntax, closedness, substitution, `ControlStep`, and `ContextItem` frames.**
   - Checked on `main`: `Expr`, `Value`, `funRec`/`letIn`/`letCont`, `Closed`, `subst`/`substList`/`substValues`, `ControlStep` (`BetaS`/`CaseS`, `controlStep_preserves_closed`), and `ContextItem`/`fillItem_injective`/`fillItem_noValue_injective`.
3. **RB-1c (Next proof step): Unified `λRust` `HeadStep`, `EctxiLanguage`, and `lrust_adequacy` heap interpretation (`lang.v` + `heap.v` + `lifting.v` + `adequacy.v`).**
   - Combine `ControlStep` (`#5828`) with memory/`BinOp`/`Fork` rules (`#5755`), instantiate `EctxiLanguage`, extend `safe_nonracing` / `adequate_nonracing` to arbitrary nonempty evaluation contexts, and port the `λRust` heap ghost-state interpretation (`lrustGS` / `lrust_adequacy`).
4. **RB-2a (Landed in `#5792`, `#5813`, `#5851`): Atomic lifetime laws, standalone conditional intersection registry, and concrete one-entry kill.**
   - Checked on `main`: `lft_tok`/`lft_dead`/`atomic_ctx`/`atomic_lft_create` (`#5792`), `intersection_ctx`/`intersection_register`/`intersection_lookup_acc`/`intersection_process_affected` (`#5813`), and `entry_alive`/`entry_dead`/`lifetime_entry`/`count_ticket_issue`/`count_ticket_bound`/`entry_inheritance_fill`/`lifetime_entry_kill` (`#5851`).
5. **RB-2b (Next proof step): Full Lifetime Logic termination & borrow API (`lifetime/model/*` + `lifetime_sig.v`).**
   - Unify atomic and intersection authorities in `mgmtN`, replace the local death continuation with full `lft_vs_go`, prove multi-entry lifetime termination (`lft_kill`), `lft_incl`, and the full borrow API (`bor`, `bor_create`, `bor_acc_strong`, `bor_sep`, `rebor`), sealed behind a clean header (`Defs.lean` / `Thms.lean`).
6. **RB-3: Fractured and non-atomic persistent borrows (`frac_borrow.v`, `na_borrow.v`).**
   - Port `&frac{κ}P` and `&na{κ, p}P` with `[Na : t]` thread tokens atop `iris-lean`'s `NaInvariants`.
7. **RB-4: Semantic types & fundamental theorem core (`typing/{type,programs,own,int,uniq_bor,shr_bor,borrow,function,cont}.v`).**
   - Define `ty_own`/`ty_shr`, semantic typing judgments, and prove core rules of Theorem 7.1, plus `type_soundness_closed` (Theorem 7.2).
8. **RB-5: Unsafe standard library verifications (`typing/lib/*`).**
   - Start with `Cell<T>` (lifting `#5646` from a standalone sequential model to a real `λRust` + `na_borrow` proof of `!Sync` interior mutability), then `mem::swap`, `RefCell`, `Rc`, `Mutex`, `Arc`, `RwLock`, `spawn`/`join`.

### Track B: Stacked Borrows (POPL 2020)

1. **SB-1 (Landed in `#5750`): Complete single-location POPL 2020 Stacked Borrows operations (Fig. 3 + Fig. 4).**
   - Checked on `main`: `access1`, `dealloc1`, `grant`, `reborrow1`, `retag1` with all four permissions, `tagged`/`untagged`, active `CallId` protectors, freeze-sensitive/two-phase/raw retagging, `access1_preserves_protected`, exact relational characterizations, and `rfl` regressions for paper Examples 1, 2, 2-down.
2. **SB-2a (Landed in `#5807`, `#5845`): Finite block/range memory & typed freeze-sensitive retagging.**
   - Checked on `main`: `forEach`, `memoryAccess`, `memoryDeallocated`, `reborrowRange`, `readMem`/`writeMem`/`freeMem`, `heapBlockExact`, `copyRange`/`writeRange`/`freeRange` (`#5807`), plus `PointeeType`, `visitFreezeSensitive`, `reborrowTyped`, `retagTyped`, `retagMemory`, and exact pointwise/frame characterizations (`#5845`).
3. **SB-2b (Next proof step): Allocation/call lifecycle, full sequential calculus, and `steps_wf` (`expr_semantics`, `bor_step`, `lang.v`, `steps_wf.v`).**
   - Add `Alloc`/`InitCall`/`EndCall`, expression syntax, substitution (`subst_map.v`), full `bor_step` operational semantics, and global state well-formedness preservation (`steps_wf`).
4. **SB-3: Coinductive behaviors & CMRA-indexed local simulation (`sim/{behavior,cmra,invariant,local,global,adequacy,program,refl}.v`).**
   - Define `behave` via Mathlib `OrderHom.gfp`, instantiate the `Res` CMRA using `iris-lean`'s `Iris.Algebra` (no Iris logic or step-indexing!), prove `sim_prog_sim_classical` (using `Classical.em` for `stuck_decidable`) and `sim_mod_funs_refl`.
5. **SB-4: Principal optimization proofs (`opt/{ex1,ex2,ex2_down,ex3_down}.v`).**
   - Prove `ex1` first (unprotected `&mut` read hoisting), then `ex2` (`SharedRO`), then `ex2_down` and `ex3_down` (protected references).

### Track C: Tree Borrows (PLDI 2025)

1. **TB-1 (Landed in `#5761`): Complete one-byte PLDI 2025 Tree Borrows permission/access/retag/protector-end/dealloc core + one-byte read commutation.**
   - Checked on `main`: `Relation`, `Permission` (`reserved conflicted`, `reservedIM`, `active`, `frozen`, `disabled`), `InitStatus`, `Protector` (`weak`/`strong`), `applyAccessPerm`, `Tree.applyAccess`, `Tree.retag`, `Tree.endCall`, `Tree.checkDeallocate`, well-formedness preservation, and one-byte read commutation/persistence (`applyAccessPerm_read_commutes`, `applyAccessPerm_read_persistent`, `Tree.read_commutes`).
2. **TB-2a (Landed in `#5805`): Example 19 (`read_reorder`) in the abstract per-offset sequential copy/bind model, including matched failure.**
   - Checked on `main`: `Forest.read_commutes`, `Forest.read_failure_iff`, `AddressedState.copy_failure_iff`, `AddressedState.copy_commutes`, `adjacentReads_four_steps_iff`, `adjacentReads_can_finish_iff`, `read_reorder_four`, and `read_reorder` (4-step `EventuallyEqual` over any `ReadWellFormed` `AddressedState` and arbitrary non-copy/let `other : StepRelation`, covering stuck/faulting prefixes without assuming admissibility).
3. **TB-2b (Next proof step): Full sparse per-node / numeric-tag Rocq correspondence & complete sequential operational semantics (`locations.v`, `tree.v`, `bor_step`, `lang.v`, `steps_wf`).**
   - Bridge the per-offset path-tagged `Forest` and abstract `other : StepRelation` to Rocq's sparse per-node permission maps, numeric tags, full multi-byte `bor_step` (writes, retags, protector-end implicit accesses, deallocation), and `lang.v` `prim_step` instantiation.
4. **TB-3: Port Simuliris core (`slsls`, `sim`, `slsls_adequacy`) atop `iris-lean`.**
   - Build the reusable Iris-based stuttering local simulation framework (`simuliris/theories/{logic,simulation}/`).
5. **TB-4: `trees_equal` simulation invariant & Tree Borrows program logic (`trees_equal/*`, `logical_state.v`, `step_laws/*`, `adequacy.v`).**
   - Port `perm_eq_up_to_C` (including `pseudo_conflicted`), `trees_equal_preserved_by_access`, `trees_equal_remove_call`, `log_rel_adequacy`, and `refl`.
6. **TB-5: Principal contextual-refinement proofs (`examples/*`).**
   - Stage in order of difficulty: `unprot_mutable_delete_read` (Ex. 1) → `unprot_shared_delete_read_escaped` (Ex. 17) → `prot_shared_insert_read` (Ex. 15) → `prot_mutable_reorder_write_up_activated_paper` (Ex. 18) → remaining protected read/write reorderings.
