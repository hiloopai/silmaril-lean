# Keeping an exact grade when action effects change

**A bound on action grades does not preserve derivability with every
choice of rules.** If the target gives stronger guarantees, a typing
may need effect weakening to recover its original grade. When only action
grades change, this rule at the typing flag suffices for all four
judgments. If the action grades agree, every rule set works.

[Neel Krishnaswami][notice] proposes X1 in *ssa-v2*, concurrent
`theorems.md` §6.6 and `model.md` §5.14. The [calculus][release] is
his, at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. The following
proofs and counterexample are Silmaril’s.

## Choose a transport theorem

Fix the signature and both designations, the interpretation, the
thread model, the annotated operation specifications and the axiom table.
For target effect algebra `H`, [`C : Actions H`][defs] supplies the
source's action grades and argument-independent bounds. The grade
carrier, operations, order, predicates, observation and thread
generators are shared. The grade map is the identity.

| What you can prove at each argument | [Theorem][proof] |
| --- | --- |
| The target and source action grades agree | `C.of_eq` |
| At every precondition, target grade ≤ source grade, and `R false .subEffectReg` | `C.of_le` |
| At each precondition and argument, either equality or the permitted weakening with its bound | `C.transport` |

The conclusion keeps the terms, assertions, label types, mode, grade
and equation flag. Only `op` and `opFresh` may need an extra step.
Monotonicity bounds the action **followed by the continuation**. The
proof also transports typing premises inside equation laws.

This settles the action-grade case of X1. For a different signature
see [erased transport][erased]. General transport of annotated terms,
changes to specifications and nonidentity grade maps are outside
this theorem. [Annotated logic transport](../annotated-transport.md)
handles changes to contracts, grade carriers and region axioms.

## Why permission to weaken matters

Keep the five standard SC contracts. In the source, forget just the
determinism guarantee of a read. Both algebras satisfy `ActValid`.
The standard target grade is below the source grade at every input.

Allow only `op` and `bot`. [`Read.source`][read] types a read followed
by a jump with unit in total mode. Its grade is read-only and
nonblocking, with no determinism guarantee. Every target region
derivable with these two rules has a grade satisfying `ro → det`.
Thus `Read.no_target` excludes **every** proof at the requested grade,
for any axiom table. `Read.repair` recovers the typing using just
`bot` and effect weakening.

The input assertion is empty. The obstruction concerns a syntactic
judgment quantified over by X1. It shows no difference in program
behavior and leaves the strict signature inclusion used for SC to RA
untouched.

## Can a safety example use a single grade?

At `e1f18b62aefa62af75276aac76d6e8d9d032bd37`, Krishnaswami’s
`concurrent/ra/cas.md` §8.2 item 11 proposes a one-point algebra for
a typed CAS example. The [effect laws][laws] preclude it even at the
empty context. The unit is read-only and the fork grade cannot be.
This restriction applies even if the program never forks and the
safety proof needs no effect soundness. The last example below checks
the obstruction for any thread model.

## Public client

Save as `Client.lean` at the library root.

```lean
module
import Silmaril.SSA.ActionTransport.Read.Thms

namespace SSA.ActionTransport
open Designated.Ref Designated.SC.Std Lockset.Ref

variable {A : Type} [DecidableEq A] [Infinite A] {Ax : CAx (thr A)}

-- Even with valid action grades, this rule set does not transport every judgment.
example : ¬ (∀ j, CDerOn (specs A).lift (Read.actions A).source Ax Read.rules j →
    CDerOn (specs A).lift (eff A) Ax Read.rules ((Read.actions A).map j)) :=
  fun transport => Read.no_target (transport _ Read.source)

-- With all rules available, every judgment transports, including equations.
example {j : CJudg (thr A) (Read.actions A).source}
    (h : CDer (specs A).lift (Read.actions A).source Ax j) :
    CDer (specs A).lift (eff A) Ax ((Read.actions A).map j) :=
  ((Read.actions A).of_le Read.bounded trivial h.toOn).toCDer

end SSA.ActionTransport

namespace SSA.Designated.Ref
open Nom SepAlg

-- Even in the empty context a concurrent effect algebra needs distinct grades.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
    {I : Interpretation A B W} {T : ThrModel I N}
    (H : CEffAlg T) (Γ : Ctx S) : H.one (Γ := Γ) ≠ H.fork :=
  fun eq => H.pred_fork .ro (eq ▸ H.pred_one .ro)

end SSA.Designated.Ref
```

```sh
m=Silmaril.SSA.ActionTransport.Read.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-stage-ops.md
[erased]: designations-311db28d.md
[defs]: ../../../../Silmaril/SSA/ActionTransport/Defs.lean
[proof]: ../../../../Silmaril/SSA/ActionTransport/Thms.lean
[read]: ../../../../Silmaril/SSA/ActionTransport/Read/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EffAlg/Thms.lean
