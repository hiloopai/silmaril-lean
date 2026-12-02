# Example 18 contextual boundary and scalar continuations

## Frozen theorem

`prot_mutable_reorder_write_up_activated_paper_ctx` proves
`ctx_ref prot_mutable_reorder_write_up_activated_paper_opt
prot_mutable_reorder_write_up_activated_paper_unopt`, with the optimized
term as target. `ctx_ref` quantifies over a syntactic context `C`, a
function name `fname`, its formal `x`, and a common program `p`. Each
function already in `p` must be well formed and closed under its own
formal, `C` must be well formed, and the union of the two plugged
free-variable sets must be contained in `{x}`. The Tree Borrows
well-formedness predicate includes the value well-formedness check and
excludes literal places. The two whole programs insert
`(x, fill_ctx C e)` at `fname` in `p`.

Whole-program refinement starts both programs in the empty initial state
at `main([poison])`. Under source safety it gives target safety,
target-to-source fair divergence, and a related source main return for
each finite target main return. The result observation relates two
places without exposing their locations, relates value lists pointwise,
and allows any target scalar against source poison.

The proof first establishes the open `log_rel` judgment in `sborGS`.
`gen_log_rel` quantifies over closing maps of related results and
carries thread ownership through the simulation. The proof introduces
related values for the free `f` closure, input pointer and `g` closure.
It uses `sim_call` for both unknown calls and resumes with their related
results. `open_to_closed_call` uses the source lookup, the logical
program relation, the installed programs and the external relation on
call arguments. The closed theorem instantiates `log_rel_adequacy` at
`#[sborΣ]`. That proof lifts through the syntactic context and function
binding and extends the related program using reflexivity for the other
well-formed functions. `prog_rel_adequacy` initializes the state
interpretation and relates poison; generic `slsls_adequacy` derives the
source `main` lookup from safety and extracts the three behaviors.
These are proof resources and constructions. The contextual theorem
exposes the context, closure and program premises above and the source
safety implication in `prog_ref`.

## Lean theorem and the obligation that changed

`Graph.SharedWriters.literal_adequacy` starts from literal `InitCall`
in supplied physical pools. It requires related well-formed states,
an incoming aliased root with a related public byte, owner bounds,
scope and access evidence, and physical source `Finite.Safe`.
Its Lean-only restrictions include the certified CPS plan for `f`,
certified bodies and a source-lookup certificate for `g` and its
helpers, fixed-point memory access permits, private-region separation,
and finite certified fork trees and cyclic store scripts with their
footprint policies. The shared-writer policy allows compatible callee
and cycle stores on public bytes. Ordinary peers still use exact
frames. The result gives target safety, matching finite physical
selections and per-slot returns, and fair-round reblocking on the
growing pools. `Observes` compares empty return values and adds
`PostExit` for slot zero. The proof works with live peers after the
caller returns. [Lean statement](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Graph/SharedWriters/Thms.lean)

Before this extension the active callee certificate could sequence
an anonymous let or use the fixed identity continuation of
`Graph.Body.bind`. `Graph.Body.letResult` accepts named continuations
over the existing expression syntax. Its premises are a related
right-hand side, syntax certificates for both open templates, and a
body certificate after substituting any pair of related singleton
scalars. `Graph.prim` lifts a real RHS step under each let frame
with the same access effect. At a result, the real bind steps use
`Expr.bindResult` to enter the certified residuals without changing
either shared state. Substitution uses lexical shadowing. The syntax
certificate supplies the source no-fork replay and the post-entry
code classification even before the bound value is known. Both bind
steps consume a physical selection, so the existing rank and fair
reblocking continue to apply.

`Graph.bind_captured_stores` derives the continuation premise for any
finite chain of permitted stores using the captured value. The proof
specializes the template and certifies its residual by induction over
the sites. The physical client `literal_captured_stores` instantiates
the disjoint growing-pool specialization at literal aliased entry.
After a peer fork, the cycle writes `41`. The callee reads and binds
it, shadowing its formal parameter, and the cycle then changes the
input to `20`. Two actual stores use the captured `41`, and the
residual callee returns `41`. Finite adequacy supplies the matching
source selections under physical source safety.
[Binding statements](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Graph/Thms.lean)
[Physical client](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

## Remaining obligations

The continuation rule covers singleton scalar results and replay-safe
templates with literal helper operands. A contextual theorem still
needs arbitrary related closing maps over the entire transformation,
including the closure arguments and results at the unknown calls. It
needs a logical state interpretation for arbitrary admitted memory and
thread interference, including the private heaplet and runtime
protector ownership through `f`, `g`, and cleanup. It also needs
compatibility under general well-formed syntactic contexts, reflexivity
of the surrounding program, and adequacy from the frozen empty
`main` harness with its observation relation. The currently supplied
literal-entry state and finite peer certificates bound the operational
proof. The frozen theorem imposes no initial birth budget.

## Frozen anchors

Paths are relative to `coq_artifact/simuliris/theories/`. The archive
SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–58,94–114,126–158`
  fixes the terms, logical statement, unknown calls, cleanup, contextual
  corollary and archived assumptions output.
- `tree_borrows/behavior.v:9–59` and `simulation/behavior.v:15–25`
  fix the observations, context well-formedness and whole-program clauses.
- `simulation/gen_log_rel.v:29–34,59–72,130–167`,
  `tree_borrows/refl.v:45–61` and `tree_borrows/log_rel_structural.v:45–85`
  fix the logical call and substitution relations, let compatibility,
  and evaluation-context and syntactic-context lifting.
- `tree_borrows/expr_semantics.v:460–463,489–504` gives the executable
  `LetPS`, `CopyBS`, and `WriteBS` rules used by the scalar example.
- `tree_borrows/logical_state.v:165–172`,
  `simulation/closed_sim.v:629–693`, `tree_borrows/adequacy.v:31–65`,
  and `simulation/adequacy.v:311–354` locate state interpretation,
  call closure, Iris initialization and behavior extraction.
