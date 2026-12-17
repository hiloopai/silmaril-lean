# Base S2 with the typed heap equations

**Syntactic weakening fails for signatures allowed by §1.1.** One extra
instruction suffices. All five built-in contracts and all the typed heap
equations remain available. Adding an unused location loses two equations
and the deterministic grade of two typings. All four weakened judgments
remain valid on the machine.

[Neel Krishnaswami][notice] wrote *ssa-v2*, its calculus and soundness
proofs. The source here is `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§1.1, 1.5, 3.10, 4.1, 4.7–4.11, 5.1, 6.1,
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/Ref/{Judge,Replace,Sound}.lean`. The separation, grade
projection and contract repair are new. [One-step soundness][step]
adapts his induction to allow further rules at any depth.

## The programs and the missing information

Both [programs][terms] start and finish with empty owned heap. They
allocate a cell at `x`, then free it. `direct` returns the pointer value
`ptr x`. `indirect` calls `reserve (ptr x)`, reads **that second cell**,
frees it and returns the value read. Both are ordinary sequential
`LTm` programs. Neither dereferences `x` after free.

The [signature][signature] implements `reserve` by standard fresh
allocation. Its contract promises a singleton at the returned address
containing either the argument or some pointer. Built-in allocation
promises the argument exactly. Both contracts are valid with arbitrary
compatible frames. A fresh cell address says nothing about freshness
of a pointer **stored in it**.

In the empty context every pointer is fresh for the environment. The
[typing proof][typing] therefore supplies §4.10 with a hidden name,
the same pointer as result and empty final heap. The input is strictly
exact. Fixing the hidden name fixes both the heap and the value. The
[comparison][compare] applies replacement with an identity caller to
each total nonblocking producer and also to the scheduler choosing
between them. Arrow η and stoup β remove the caller. The final equation
requires only empty heap at the exit.

## Why no other derivation works

Add a location parameter `a`. [Redirection][redirect] changes the
argument of sequential `reserve` calls to `ptr a`. The new postcondition
entails the old one. The precondition and three flags are unchanged.
All built-in actions and the isolated threads of a parallel stay intact.
An induction preserves **derivability**, including the two typings of
each action equation, meet, effect transfer and vector replacement.
Soundness now applies to the redirected judgment.

On empty input the redirected indirect path can return `a` as a
**free name** with empty final heap. No closed region can have that
nominal outcome. Its support would have to be empty. Both scheduler
branches can exit, with distinct outcomes even after renaming private
names. This [test][test] concerns the redirected code. The two original
programs still agree in every frame.

| [Witness API][api] in `SSA.BaseInsertion.Signature.Weakening` | What Lean proves |
| --- | --- |
| `regions`, `labels`, `region`, `label` | Ordinary closed derivations with no user axioms. |
| `no_equation`, `no_labels`, `no_region`, `no_label` | No derivation of the literal weakening, even with the larger rule set. For typings this excludes either mode at any deterministic grade. |
| `endpoints`, `weakened_nb`, `valid_wk` | Both producers still type individually. The scheduler retains totality and nonblocking. Semantic weakening holds for every judgment. |
| `exact_repair` | Strengthening just the stored-value contract restores all four derivations under any binder, on the same machine. |

## Rule and effect scope

* [`Graded`][rules] closes the 123 base inferences, all 14 heap schemas
  and the two general action/havoc schemas of the [S4 signature][signature].
  [`Graded.schema`][grade] supports substitutions and frames with both
  partial typings at the conclusion (§4.1). The extra instruction has
  no equation identifying it with built-in allocation.
* Fresh vectors of arbitrary length are allowed in total inhale,
  cancellation and inline replacement. For zero names replacement can
  use a merely precise input. The two endpoint typings are required.
  The replacement rule even omits the separate caller typing, so
  imposing that premise cannot remove the exclusion.
* `WithVectors` uses the pinned three flags. `Graded.project` and
  `Graded.not_wk` extend exclusions to region algebras satisfying
  `FlagLaws`. These specify the generators and preservation of the
  flags under sequencing, join and weakening. Order respects the flags
  by `EffAlg.pred_le`. The concrete `realEffects` adds a fourth flag
  distinguishing actions from ghosts. Order is reverse implication
  on each predicate, sequence and join are conjunction, the unit has
  every predicate and iteration is identity. The order is independent
  of the assertion and context. Action grades ignore the argument.
  See `real_order`, `real_le_subst` and `real_both` (§1.5).
  `unmarked_failure` lifts each witness without promising the extra flag.
  `real_failure` instantiates it for the equation. Label grades in the
  base port remain `Fx`. Additional rules testing a fourth label
  predicate and tables accepting semantic typings alone are outside this result.

**Five actions alone.** The [allocation expansion](allocation-congruence.md)
restores the earlier isolated-cell example. It is present here too,
but applies only to built-in allocation. This result leaves S2 with
only the five standard actions and the typed heap table open.

## Reproduce

```lean
module
import Silmaril.SSA.BaseInsertion.Signature.Weakening.Thms
open SSA.BaseStructure SSA.BaseInsertion.Signature SSA.BaseInsertion.Signature.Weakening

example : WithVectors (equation ℕ) ∧ ¬ WithVectors (wk loc (equation ℕ)) :=
  ⟨.of_der (regions ℕ), no_equation ℕ⟩
```

The [client][client] also constructs an `allocNew` instance with both
partial proofs. Use the same root for the [transitive audit](../checks.md#checking-a-silmaril-checkout).

```sh
mod=Silmaril.SSA.BaseInsertion.Signature.Weakening.Thms
lake build --wfail +$mod
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/SignatureWeakening.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod +Silmaril.SSA.BaseInsertion.Signature.RecordTests.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[signature]: base-extra-action.md
[step]: ../../../../Silmaril/SSA/BaseStructure/StepSound/Thms.lean
[terms]: ../../../../Silmaril/SSA/BaseInsertion/Signature/Weakening/Defs.lean
[api]: ../../../../Silmaril/SSA/BaseInsertion/Signature/Weakening/Thms.lean
[rules]: ../../../../Silmaril/SSA/BaseInsertion/Signature/VectorRules/Defs.lean
[grade]: ../../../../Silmaril/SSA/BaseInsertion/Signature/VectorRules/Thms.lean
[typing]: ../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Weakening/Typed.lean
[compare]: ../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Weakening/Compare.lean
[redirect]: ../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/VectorRules/Sound.lean
[test]: ../../../../Silmaril/Proofs/SSA/BaseInsertion/Signature/Weakening/Distinguish.lean
[client]: ../../../../tests/ssa/SignatureWeakening.lean
