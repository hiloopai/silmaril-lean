# Ordinary SSA in Neel Krishnaswami’s label calculus

**Neel Krishnaswami** developed the block calculus and its proofs in
*λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md` §§3–4 and
§5 item 6, and `lean/SSA/Ord/`, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [author and permission notice][notice]. The note’s SHA-256 is
`f697b142814c7bf1989f7ff38edef72f3b6280c24ef7c3925564769dc761302b`.

The [port][ord] retains his proofs. [SSAOrdinary][new] adds the searches,
the printed conversion algorithms, the direct label translation, the
dominator round trip, the local thinning argument and counterexamples.
Names below are relative to `SSA.Ord` unless qualified.
`SSA.Rgn.Eqv` is equality of translations in the label calculus.
Figure, equation and lemma numbers refer to Jad Ghalayini and Neel
Krishnaswami, [*The Denotational Semantics of SSA*][ssa], §4.4.

## Blocks, scope and trees

| Note | Claim and premises | Proof or correction |
| --- | --- | --- |
| §§3.1–3.3 | Each block checks under its own assumptions and parameter. Its ordered definitions extend the scope for its children. Jumps see exits and children of ancestors, including the node’s own children. The parent function must be rooted. | [Syntax][syntax] uses typed positions and distinct binder names. [`Iface.derives_iff`][dom] identifies the typed rule with both set inclusions in `Flow.IsDer`. |
| §§3.2, 3.5 | The note takes the union of jumps in the case arms. The port’s `J` can also grant unused permissions. | [`Prog.exact_jump`][regions] identifies each exact successor with an occurring local label and its global name. [`unused_permissions`][examples] makes two blocks reachable only in the larger graph. Occurrence does not imply execution. |
| §§3.4–3.5 (D1–2) | Ancestors lie on every entry path. When all labels are reachable, the immediate-dominator tree realizes every strict dominator and supports a derivation whenever any tree does. | [`Derives.anc_mem_path`, `Derives.domTree`, `sanc_domTree_iff`][dom]. [`Iface.checkDominance_iff`, `findIdom_iff`][search] decide the reachable criterion. [`computed_idoms`][examples] gives main → loop → body in Fig. 3b. The [flat tree fails][loop] because body uses a loop binding. |
| §3.6 (P), (N-dom), (N1–3), (N2′) | Live variables form the least backward solution. Nesting propagates to predecessors until the binder. Input-only liveness at main forces nesters of reachable nodes to strictly dominate them. A derivation implies nesting. The full converse needs consistency, reachability and disjointness of each node’s assumptions from its own bindings. | [Nesting proof index][nest]. On reachable graphs irreflexivity follows. Restriction to reachable blocks preserves their live sets and nesting, yielding a derivation there under the same freshness premise. `freshness_needed` refutes the converse with self-use. `unreachable_fork` refutes the full-table converse without reachability. |
| §3.6 (N4), §4.3 (H1) | On a finite reachable derivable graph, nesting and dominance give the least and greatest strict ancestor sets. Intermediate trees still need jump visibility. Hoisting all movable children decreases total depth. | [`ancestry_bounds`, `invalid_intermediate`, `hoist_nestingTree`][nest]. [`no_full_idoms`][examples] shows why (D2) also needs reachability. All-path dominance at a dead target is vacuous. |

Given a typed `P`, `P.findIdom b` returns `none` for an unreachable
block and `some none` when main is its immediate dominator.
`Flow.canReach_spec` certifies the avoiding-path search behind this test.
`Iface.checkDominance_eq_nesting` relates the two decision procedures
when all blocks are reachable.

The [comparison with Roland Leißa and Johannes Griebler][lg] concerns
literal function references. An escaped closure can be invoked without
a static edge to its code. General typed closure conversion remains a
research question.

## Conversion and equality

| Note | Claim and premises | Proof or correction |
| --- | --- | --- |
| §4.1 (R1), eq. 23 | A typed subtree gives a strict region in the extended entry scope. Pure lets, operations, pair elimination, payload cases and abort translate directly. Jumps project from the stoup and groups use simultaneous fix. | [`Iface.Der.reg_isStrict`][strict], [`Tmr.tr_direct`, `SRgn.tr_direct`][regions]. |
| §4.2 (R2a–b), Figs. 23–24, eqs. 19–20, Lemma 4.4 | Name operands left to right, taking the atomic clause first. Normalize the bodies of every group. A normal continuation stays normal. Equality holds for arbitrary continuations. | [`Paper.anfLet_atomic`, `anfLet_normal`, `anfLet_eqv`, `anf_normal`, `anf_port`][paper]. The [port’s `SSA.Rgn.strict_eqv`][strict] covers its separate algorithm, which recursively names even operands of atoms. Both versions include Krishnaswami’s iteration clause. |
| §4.2 (R2c–d), Fig. 25, eq. 28, Lemma 4.5 | Carry a group down past lets, merge nested groups, split cases into fresh blocks and run ANF again on children. A normal body and basic accumulator yield basic blocks. | [`Paper.Collect` rules][alg], [`collect`, `Collect.basic`, `Collect.eqv`, `Collect.port`][paper]. [Termination][total] orders calls by case/group count and then size. `Compiles.named` justifies variable-only binary lets. `adjust_eqv` replaces abort bindings throughout the tree. `strict_eqv` proves (R2). |
| §4.2 (R4–5), eqs. 29–30 | Erasure retains the parent tree. Restricting the lexical scopes and label contexts to occurrences reconstructs the very same region. Rebuilding instead on reachable dominators preserves meaning. | [`SRgn.reg_der`][erase], [`Der.reg_fv`][fv], [`Der.reg_shrinkJ`, `Prog.exact_exact`][exact], [`SRgn.domRegion_eqv`, `Paper.back_dominators`, `Der.strict_domRegion`][regions]. The label round trip substitutes `flat`. |
| §4.3 (S1–3), (H2–3), (R3), Lemmas 4.6–7 | Sink siblings only when all incoming jumps come from moved or receiving subtrees. Reachability gives progress toward the dominator tree. Finiteness bounds the added ancestor pairs. Each move preserves meaning. Unchanged subtrees agree up to sibling permutations in a common fresh scope. | [Sink, hoist, subtree and reordering proofs][reorder]. `Der.reg_eqv` uses reachability. `Der.reg_eqv_general` first prunes. [`Reorder.derives_pull`][regions] transfers typing from the interface granting the permissions to the one requiring them. `SRgn.reorderOfSameBlocks` needs matching named syntax, label types and binding telescopes. |
| §4.4 (DC2–3) | Dead nodes form whole subtrees. Any parent-preserving restriction with a derivation preserves meaning. Remove unused value, pure operation or pair bindings if strict descendants need none of the removed definitions. | [`Der.unreach_of_anc`, `reg_eqv_restrict`, `reg_eqv_reachPar`][dc2] use where-group elimination. [`Blk.Dead`][dc3] checks the remaining instructions. [`Der.thin_below`][dead] constructs compatible global names on a full tree. Effectful instructions stay. [Parameter removal][param] also changes jumps. |

**Two qualifications to equation 28.** A case can already be a terminator.
[`case_overlap`][examples] gives unequal outputs of equal meaning.
`Paper.collect` defaults to keeping such cases. Pass `false` to split them.
`needs_anf` shows why atomicity alone in (R2c) is insufficient for totality.
A jump carrying unit needs a name first. The port collects groups bottom-up
without repeating ANF. The bridges establish inherited equality across
these implementation choices.

## Scope of the comparison

- **§5 item 6.** Figure 26 uses atoms where ordinary SSA admits nested
  constructor values. Both bind case payloads locally. Splitting a case
  passes these payloads to fresh labels. Ordinary abort ends a block.
  Exact labels and minimal variable scopes remove dependencies on ambient
  permissions. An unannotated injection leaves one summand undetermined.
  Main has neither a parameter nor a target label and stays fixed under
  reorderings.
- **Limits.** These proofs use Krishnaswami’s two effects and typed syntax.
  They do not establish reflection into the paper’s independent equational
  theory. The pruned round trip can drop labels. It gives no literal
  permutation of an arbitrary original table. The alternative single-loop
  proof sketched in §4.3 is unnecessary for (R3) and is outside this API.
  The finite searches and `Paper.strict` execute. Erasure and typed
  rederivation use classical choices of contexts and sibling order.

Build the [axiom audit][audit] and examples with
`lake --wfail build +Silmaril.Proofs.SSA.SSAOrdinary.Axioms`.

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[ssa]: https://arxiv.org/abs/2411.09347v2
[nest]: ../../ssa-nesting.md
[lg]: ../../ssa-parameters-lg.md
[reorder]: ../../ssa-reorder.md
[param]: ../../ssa-parameters.md
[ord]: ../../../../../Silmaril/SSA/Krishnaswami/Ord
[syntax]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Syntax/Interfaces/Defs.lean
[dom]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Dominance/Thms.lean
[loop]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Example/Thms.lean
[strict]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Strict/Thms.lean
[erase]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Erase/Thms.lean
[fv]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Shrink/Thms.lean
[exact]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/Exact/Thms.lean
[dc2]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/DC2/Thms.lean
[dc3]: ../../../../../Silmaril/SSA/Krishnaswami/Ord/DC3/Defs.lean
[new]: ../../../../../Silmaril/SSA/SSAOrdinary
[search]: ../../../../../Silmaril/SSA/SSAOrdinary/Thms.lean
[alg]: ../../../../../Silmaril/SSA/SSAOrdinary/Paper/Defs.lean
[paper]: ../../../../../Silmaril/SSA/SSAOrdinary/Paper/Thms.lean
[regions]: ../../../../../Silmaril/SSA/SSAOrdinary/Regions/Thms.lean
[dead]: ../../../../../Silmaril/SSA/SSAOrdinary/Dead/Thms.lean
[examples]: ../../../../../Silmaril/SSA/SSAOrdinary/Examples/Thms.lean
[total]: ../../../../../Silmaril/Proofs/SSA/SSAOrdinary/Total.lean
[audit]: ../../../../../Silmaril/Proofs/SSA/SSAOrdinary/Axioms.lean
