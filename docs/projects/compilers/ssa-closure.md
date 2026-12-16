# Typed closure conversion to ordinary SSA

**Neel Krishnaswami** developed the lexical and ordinary calculi in
*λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md` §§3.6, 4
and §5 item 8, and `lean/SSA/`, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the [notice][notice]
and [ordinary SSA proof index][ordinary]. He leaves higher-order label
scope open. The compiler, runtime, proofs and examples here are new
Silmaril work. They use his original syntax, relational interpretation
and equations.

**A definition must be available when a closure is created. Its value
travels with the closure.** A later caller can invoke the closure even
outside that definition's dominance subtree. For every typed program
below, the ordinary output has an exact jump graph, admits a derivation
on that graph, and returns exactly the source results.

## Source and target

The source is [typed SSA in continuation-passing style][syntax].
`SSA.Closure.Schema` specifies argument types, user operations and a finite
list of code sites. A site declares a class and a context of free variables.
Two occurrences with the same signature can contain different bodies.
A site body sees its argument and that context. The entry sees the inputs.
Labels can occur in arguments, products, sums, results and captured
environments, including recursively at their own class.

`Body.label` binds a first-class label. A typed variable map specifies
which bindings are in scope there. [Name resolution][scope] can compute
this map. `Body.call` transfers to a computed value. [`Body.apply`][higher]
implements a returning call when the callee accepts a pair of the argument
and a return continuation. The continuation captures the caller's locals.
All sites share the final program result type.

The [compiler][compiler] emits an entry step and a loop with a case arm
per site. Each activation either returns or sends a tagged pair of
environment and argument. The selected arm substitutes product projections
for the block's free variables. Two pure instruction families extend
the target signature. `save` constructs data and `request` extracts a
tagged packet. The [runtime][runtime] implements both on finite trees.
Neither runs a block. Only the code table is bounded in advance.

`Program.lexical` binds the loop result and branches to the sole exit.
[Shared strictification][sharing] and erasure yield `Program.ordinary`.
The earlier [finite dispatch law][table] requires targets visible to
the receiver. Here a single dispatcher has the code for every tag.
Its arms recover the creating scope even when the caller has no
corresponding variables or labels.

## Proof index

Names are relative to `SSA.Closure`. Import [`Silmaril.SSA.SSAClosure.Thms`][api].

| Question | Result and hypotheses |
| --- | --- |
| What must the creator see? | [`Scope.exists_select_iff`, `select_unique`, `captures_iff`][scope]. Name-preserving resolution is possible exactly for a subset of available names. It is unique with distinct available names. Given incoming live names and a complete enumeration, the local bindings needed by the literal must already be available. |
| Where is dominance needed? | [`Scope.capture_dominates`][scope] uses only input-only liveness at entry and the literal reference. The owner is the creator or strictly dominates it. [`Scope.closed_iff_dominates`, `layout_iff_dominates`][higher] specialize to a finite parameter graph with exhaustive, injectively named identities. Closure at entry is equivalent to local direct parameter use there and dominance at each creation. Existence of a layout is equivalent under full reachability. Dominance at dead creators is vacuous. |
| Can captures be inferred? | [`Scope.fields_exact`, `fields_sub`, `reference`][higher]. Filter the ordered parameter identities by backward liveness, including transitive requirements through literals. Each required field is the creating parameter or an incoming field. The reference edge alone proves this inclusion. |
| What does an indirect call recover? | [`Runtime.closures`, `transfers`][data] are bijections for lexical bindings and call packets. [`Runtime.thaw_close`, `Program.dispatch_close`][sem] recover the exact site and captured tuple for arbitrary caller locals. |
| What holds by the inherited equations? | [`unpack_capture`, `Program.dispatch_beta`][convert] reduce a known tagged packet to the open body by substitution. [`Runtime.request_inject`][sem] identifies the packet issued for a literal in the concrete runtime. [`Program.ordinary_eqv`, `dominators`][convert] compare the output with the lexical loop for any rooted full derivation and for the direct translation on reachable dominators. These equations require no laws for the added primitives. |
| Does the ordinary graph typecheck? | [`Program.derives`, `exact_jumps`, `uses_dominated`, `derives_dominators`][convert]. Every external block use is an input or is bound at a strict dominator. Pruning gives a derivation on immediate dominators. These results require no reachability, acyclicity or dominance premise on the source calls. |
| Which executions agree? | [`Body.step_iff`, `Program.dispatch_iff`, `run_iff`, `ordinary_results`, `dominator_results`][sem] preserve and reflect finite returns for arbitrary pure functions and relational effects. The exit injects the result with `Sum.inr`. `infinite_iff` compares infinite call sequences at dispatcher boundaries. |

## Reproduce

Build the public examples and their [transitive axiom audit][audit], then
extract and run the client below from the repository root.

```bash
set -eu
lake --wfail build +Silmaril.Proofs.SSA.SSAClosure.Axioms
tmp=$(mktemp -d)
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' \
  docs/projects/compilers/ssa-closure.md > "$tmp/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$tmp/Client.lean"
```

The [three-site program][chain] constructs a chain of closures of unbounded
depth. The [returning maker][escape] uses inferred captures and agrees with
the direct-style interpreter for all numeric inputs and fuel at least four.
`Escape.maker_not_dom_receiver` exhibits a path to the receiver bypassing
the maker in the literal reference graph.

```lean
module

import Silmaril.SSA.SSAClosure.Thms
import Silmaril.SSA.SSAClosure.Examples.Thms
import Silmaril.SSA.SSAClosure.Examples.Escape.Thms

open SSA SSA.Closure

variable {M : Schema} {Γ Δ Φ : Ctx M.sig} {R : M.T} (P : Program M Γ R)

-- Any lexical continuation can follow the optimized dispatcher step.
example {k : M.Kind} {E L : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Δ) (a : Tm M.sig .pure Δ (M.arg k)) (σ : Subst Φ Δ)
    (r : Rgn M.sig (.sum R (M.packet M.sites) :: Δ) L) :
    Rgn.Eqv
      (.let_ ((dispatch M.sites P.block).subst (σ.cons (inject i (.pair (capture E ρ).tm a)))) r)
      (.let_ ((P.block i).step.subst ((Subst.ofRen ρ).cons a)) r) :=
  Tm.C_eqv (P.dispatch_beta i ρ a σ) r.tr

example (I : Runtime M) (γ : I.ctx Γ) :
    I.model.interpL P.strict.domRegion.direct γ = Sum.inr '' P.results I γ :=
  P.dominator_results I γ

-- The code table is fixed. The saved chain can grow to any depth.
example (s n : Nat) :
    Examples.machine.model.interpL Examples.program.strict.domRegion.direct (((), s), n) =
      {Sum.inr s} :=
  Examples.compiled_value s n

-- Receiver applies the returned object without naming its site.
example (k x y : Nat) :
    Sum.inr y ∈ Escape.machine.model.interpL Escape.program.strict.domRegion.direct ((), x) ↔
      (Parameters.Higher.Examples.escape false).run (k + 4) (.atom x) = some (.atom y) :=
  Escape.corresponds k x y
```

## Boundaries and references

- The general theorem starts with typed CPS bodies. It does not infer
  types or translate every untyped direct-style expression. The
  [parameter graph comparison][lg] uses Roland Leißa and Johannes
  Griebler's [*SSA without Dominance for Higher-Order Programs*][paper].
- The value domain contains code from the supplied table and finite
  saved environments. External functions, cyclic heap objects and
  a machine memory layout are outside this representation.
- The end-to-end execution theorem uses Krishnaswami's relational model
  with the specified runtime. The relational result set records finite
  returns. It cannot distinguish a blocked effect from divergence.
  The [operational extension](ssa-closure-paths.md) compares infinite
  CPS executions with paths of the emitted ordinary graph. It preserves
  ordered primitive replies and bounds the extra jumps between calls.
- `Program.strict_size` bounds strictification relative to the emitted
  lexical region. It gives no bound on runtime storage. Erasure and
  dominator reconstruction use classical choices. Equality is inherited
  through translation to the label calculus. The converse for the
  independent equations of Jad Ghalayini and Neel Krishnaswami's
  [*The Denotational Semantics of SSA*][ssa] is a separate question.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[ordinary]: ssa-v2/comparisons/ordinary.md
[lg]: ssa-parameters-lg.md
[sharing]: ssa-sharing.md
[ssa]: https://arxiv.org/abs/2411.09347v2
[paper]: https://arxiv.org/abs/2604.09961
[api]: ../../../Silmaril/SSA/SSAClosure/Thms.lean
[syntax]: ../../../Silmaril/SSA/SSAClosure/Defs.lean
[compiler]: ../../../Silmaril/SSA/SSAClosure/Convert/Defs.lean
[runtime]: ../../../Silmaril/SSA/SSAClosure/Runtime/Defs.lean
[scope]: ../../../Silmaril/SSA/SSAClosure/Scope/Thms.lean
[higher]: ../../../Silmaril/SSA/SSAClosure/Higher/Thms.lean
[data]: ../../../Silmaril/SSA/SSAClosure/Runtime/Thms.lean
[convert]: ../../../Silmaril/SSA/SSAClosure/Convert/Thms.lean
[sem]: ../../../Silmaril/SSA/SSAClosure/Semantics/Thms.lean
[table]: ../../../Silmaril/SSA/SSAParameters/Dispatch/Thms.lean
[chain]: ../../../Silmaril/SSA/SSAClosure/Examples/Thms.lean
[escape]: ../../../Silmaril/SSA/SSAClosure/Examples/Escape/Thms.lean
[audit]: ../../../Silmaril/Proofs/SSA/SSAClosure/Axioms.lean
