# Block parameters, infeasible edges and labels as values in SSA

**Neel Krishnaswami** posed these questions in *λ_SSA, ordinary SSA, and
the label calculus*, `notes/ssa.md` §5, points 7–8, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note's SHA-256 is
`f697b142814c7bf1989f7ff38edef72f3b6280c24ef7c3925564769dc761302b`.
See the [author and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The constructions and proofs below are new Silmaril work. They leave
Krishnaswami's original theorems and hypotheses unchanged.

* Parameter elimination uses his §2.7 **dinaturality** law. Deleting
  an infeasible block uses §2.6 (DC1) after simplification, or a
  generalization of §2.7 **uniformity** to a family of labels.
* For label passing, the §3.3 rule dom works on a graph of **literal
  references**. A call through a saved value need not follow an edge of
  that graph. A separate finite encoding fits the first-order grammar.

Import [`Silmaril.SSA.SSAParameters.Thms`](../../../Silmaril/SSA/SSAParameters/Thms.lean).
Names below are relative to `SSA.Parameters`. For first-order programs the
conclusion is `SSA.Rgn.Eqv`, equality inherited from the label calculus.
Krishnaswami's [`Rgn.Eqv.iff_interp`](../../../Silmaril/SSA/Krishnaswami/Lex/Sem/Thms.lean)
identifies it with equal denotations in every indicated model. A fact
about one primitive implementation alone does not supply such a proof.

## Unused parameters

A lexical label always has one argument. Use unit to represent no payload.
The executable pass changes the types at the selected positions and rewrites
the entry and recursive jumps. It keeps the external label interface fixed.

| API | Contract |
| --- | --- |
| [`drop?`, `drop_iff`](../../../Silmaril/SSA/SSAParameters/Strengthen/Thms.lean) | `drop? b = some t` exactly when `t.ren Ren.wk = b`. This includes uses in nested definitions and expressions. No dummy value of the original type is needed. |
| `detect_lookup`, `detect_before`, `eliminate_eqv` | Select a row per label, recover all original bodies exactly, and prove equality of the entire mutually recursive group. |
| [`Plan.apply_eqv_of`, `Plan.jump`, `Plan.exit`](../../../Silmaril/SSA/SSAParameters/Plan/Thms.lean) | Supply a mixture of unchanged, dropped and projected parameters. A `Row.via` requires a pure projection and a body using its result. Local equations may establish this factorization. |
| [`trim_eqv`, `normalize_blocks`](../../../Silmaril/SSA/SSAParameters/Ordinary/Thms.lean) | Trim from the leaves up. Given ordinary program `G` and entry derivation `d`, set `β := normalize n (d.reg G)`. The regenerated flat program `β.blocks` with derivation `β.blocksDer` has the original lexical meaning. |

The pass extends Krishnaswami's `lean/SSA/Lab/Strengthen.lean` partial
renamings to both contexts of a region. `gather_iff`, `pull_ren` and
`ren_of_pull` include every body of a nested recursive group. A reference
to the payload in a nested body prevents its removal. A recursive jump
that forwards the payload also counts as a use. Automatic detection is
syntactic. It does not infer arbitrary projections or compute a maximal
set of mutually redundant parameters.

In this grammar every branch argument is pure. Dropping it can remove
pure work. A preceding effectful let stays in the program. Changing a
label's type is outside the type-preserving [reordering](ssa-reorder.md)
theorem. `normalize` uses strictification, exact erasure and
[renesting](ssa-nesting.md). That last stage uses classical choice, can
change block identities and can introduce administrative blocks. There
is no claim of minimality or idempotence.

## Syntactic edges that cannot be taken

[The local checker](../../../Silmaril/SSA/SSAParameters/Prune/Thms.lean)
takes the group as a prefix `D` to delete and a suffix `M` to retain.

1. `simplify n` performs `n` bottom-up passes. It contracts pure lets,
   known injections and explicit pair eliminations. An impure payload
   still executes once. Pair components execute in their original order.
2. `cut_iff` detects exactly when a region is a weakening past `D`.
   `prune? n D M r W` tests the simplified entry and all retained bodies.
   `prune_sound` proves equality on success for **any** bodies of `D`.
   At zero passes this is the syntactic absence test of §4.4.
3. `prune_of_eqv` also accepts equational proofs of local absence. A
   rejected check is inconclusive.

A branch can also be infeasible only on reachable parameter values.
[In `Encoding.specialize`](../../../Silmaril/SSA/SSAParameters/Invariant/Thms.lean),
map each specialized label to an original label and a pure argument
expression. Prove that the original entry equals the translated new entry.
For each new label, prove that entering the original block on an encoded
argument equals executing the new open body with its jumps translated.
There is no surjectivity or injectivity premise. An original block outside
the image requires no body equation.

The proof constructs a pure map of continuation records and applies
Krishnaswami's `LEqv.whFix_pres` to both recursive definitions.
`specialize_of_simplify` accepts syntactic equality after a finite number
of passes on the original side. This bound imposes **no loop unrolling
limit**. The [loop example](../../../Silmaril/SSA/SSAParameters/Examples/Thms.lean)
uses a left-tag invariant. An arbitrary effectful test may exit or repeat.
The right arm jumps to a block with an arbitrary body. The theorem
`Examples.loop_invariant` removes that block and the redundant tag.
These are sufficient rules. They do not decide semantic reachability
or synthesize invariants.

## Higher-order scope

The first-order constructors `Ord.Tmr.br` and `Rgn.br` take a
label index as their destination. `Tm` and `Ord.Val` have no constructor
for capturing a label from that context. Even the label calculus separates
the label stoup from value variables. General indirect invocation requires
a different syntax or an explicit encoding.

### Literal function references

The [higher-order syntax](../../../Silmaril/SSA/SSAParameters/Higher/Defs.lean)
uses globally named functions and parameters, application, tuples,
projections and scoped local lets. It follows the scoping part of
**Roland Leißa and Johannes Griebler**,
[*SSA without Dominance for Higher-Order Programs*](https://arxiv.org/abs/2604.09961),
Figure 2 and §3. Main has one input. An unset function has no references.

Under [`Higher.Program`](../../../Silmaril/SSA/SSAParameters/Higher/Thms.lean)
the following results give a higher-order version of Krishnaswami's §3.6
transcription.

* `live_iff` computes free parameters through **every** literal label,
  including labels returned as results or passed as arguments. Liveness
  is the least solution by `SSA.Ord.Flow.live_least`.
* `layout_iff_derives` identifies lexical scope with the inductive dom
  rule for a finite set of functions. The function's own parameter is
  bound locally. The ownership of all other parameters and the location
  of each referenced definition are checked. Names resolve by construction.
* `exists_layout_iff` requires every function to be reachable **by
  references** from main. A layout then exists exactly when main has
  no free parameters. `closed_layout` constructs one on the nesting tree.
  `check_iff` gives an executable test with a finite enumeration and
  decidable equality of labels.
* `nesting_dominance` proves Leißa and Griebler's Theorem 1 for paths
  from any root. It assumes antisymmetry and that the root encloses the
  proposed dominator, which encloses the destination. `nesting_path`
  weakens the first two premises to a single condition on the reverse
  dependency. Neither theorem requires a closed root.

The [independent Lean comparison](ssa-parameters-lg.md) checks both directions
against the authors' published `LambdaGraph.Basic` and `LambdaGraph.Nest`,
including their actual dominance theorem. It compares scoping only.

### Applying an escaped label

An [interpreter](../../../Silmaril/SSA/SSAParameters/Evaluation/Thms.lean)
saves a function's code and the values of its live parameters. Those
values can themselves be closures. `available` proves that these names
are in scope at creation. `eval_congr`, `eval_body`, `eval_app` and
`run_eq` justify using the saved environment at every fuel bound.

In the [escaping closure example](../../../Silmaril/SSA/SSAParameters/Examples/Higher/Thms.lean),
main calls a maker and passes its result to a receiver. The receiver
invokes its parameter. `saved_value` proves that the result is the maker's
original argument, even though the maker has already returned.
`no_static_edge` and `no_direct_layout` show why replacing that
invocation with a bare code reference breaks lexical scope.

This interpreter is untyped and treats constants as opaque. Failure
includes exhaustion of depth, an unset body or a shape error. It does
not decide divergence. The scoping result gives no dominance guarantee
for a graph formed by adding dynamic call edges.

### Finite encoding in the original language

A [`Table`](../../../Silmaril/SSA/SSAParameters/Dispatch/Thms.lean)
provides an environment type for each alternative and a label taking
that environment paired with a common argument. The code is an
[indexed sum](ssa-indexed-krishnaswami.md) of the environment types.
Each target must be visible **at the receiver**.

`Table.pass_pack` proves that passing a tagged closure through a block
and invoking it equals the direct jump with its captured value.
`invoke_pack_let` retains an impure environment computation.
`invokeVal_pack` gives the ordinary-SSA result and `invokeVal_occ`
characterizes the entire static jump list, even for a known tag.
This encoding requires a finite table and first-order environment types.
It supplies no general closure conversion or equivalence between
higher-order and first-order programs.

## References and checks

The underlying two-effect presentation follows **Jad Elkhaleq Ghalayini
and Neel Krishnaswami**, [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
especially Figure 13, Figures 17–20 and §4.4. The new group proofs use
Krishnaswami's `lean/SSA/Lex/{RulesFix,RulesUni,WhereLaws}.lean` and
`lean/SSA/Ord/{DeadLet,Strict,Reorder}.lean`.

The [audit root](../../../Silmaril/Proofs/SSA/SSAParameters/Axioms.lean)
includes both sets of examples and checks transitive axiom dependencies
against the [standard policy](../../../policy.toml). Run at the repository root.

```bash
make check CHECK_TARGETS=+Silmaril.Proofs.SSA.SSAParameters.Axioms
lake env leanchecker --fresh Silmaril.Proofs.SSA.SSAParameters.Axioms
```
