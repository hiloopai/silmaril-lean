# Standard heap laws and unused observations on SC runs

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/equations.md` §4.7,
`notes/concurrent/refinement.md` §4.15 and the law premises in
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`3e4adae77e3afa317270ccc6437a6a327a5cf402`.

**All eleven standard equations and observe-discard hold at both flags
when both regions are valid on runs at the given label post.** The
comparison includes completed outcomes, finite observations, divergence,
infinite marked traces and reachable joint deadlock. No fitting-start
hypothesis needs to be added to the laws.

## Using the results

The [public header][thms] extends Krishnaswami's [SC soundness
interface][order]. In `SSA.Designated.SC.Std` the two entry points are

- `ceqReg_ax_runs`, taking an instance of [`ax`][ax] and both endpoint
  typings. Read and write-same retain their points-to premise. Commute
  retains the separated specification preconditions. Write-write,
  write-free, alloc-write, alloc-free and the four flip equations
  require no further premises.
- `ceqReg_observeDiscard_runs`, taking the family, the region independent
  of the witness and both endpoint typings. It requires no separate
  proof of functionality or existence of a witness.

Both conclude `CEqRegRuns (poolEqRuns 𝔸) L s s' P`. The flag only
selects which laws are available. In `RunOrder.Ref.CLaw`, both
constructors are available at either flag. The [concrete client][test]
constructs the typings and fitting inputs for overwriting a cell with
1 then 2 and for observing unit before returning unit.

For `hAx` and `hOD`, use `PoolRelRuns.Reg.equivRet` to project
`Pool.EquivRet` at each part. This is Krishnaswami's `PoolEqAtRuns`.
The client below spells out the comparison
without depending on a particular release of the assembly theorem.
Save it as `Client.lean`.

```lean
module

import Silmaril.SSA.RunCong.StandardLaws.Thms

namespace SSA.Designated.SC.Std

open SSA.Std SSA.Designated.Ref Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

example (h : ax 𝔸 L s s' P)
    (hv : (scRuns (thr 𝔸)).ValidReg L s P) (hv' : (scRuns (thr 𝔸)).ValidReg L s' P) :
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet (model 𝔸).Mt (thr 𝔸).sem D (s.den γ) (s'.den γ) q.1 :=
  PoolRelRuns.Reg.equivRet (ceqReg_ax_runs h hv hv')

example {A : sigD16.Ty} (F : Assn (model 𝔸).toInterpretation (A :: Γ))
    (hv : (scRuns (thr 𝔸)).ValidReg L (.observe A F s.wkG) P)
    (hv' : (scRuns (thr 𝔸)).ValidReg L s P) :
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet (model 𝔸).Mt (thr 𝔸).sem D ((CTm.observe A F s.wkG).den γ) (s.den γ) q.1 :=
  PoolRelRuns.Reg.equivRet (ceqReg_observeDiscard_runs F s hv hv')

end SSA.Designated.SC.Std
```

## Where validity supplies the missing premise

1. [`PoolRelRuns.Reg.fitting_iff`][start] restricts the precondition
   to parts admitting a one-thread pool. Existence of a start is
   independent of the result type and the names reserved. On the
   excluded parts the denotations are supported and the observer
   quantifiers in validity and both orders have no instances.
2. At a fitting part, `Pool.ValidRuns.first_step_of_hasStart` tests
   local fault at the **initial** configuration beside a quiet
   observer. A fault on the owned state alone is already a local
   fault. The stop post is empty. This argument does not require
   invariant safety of the continuation.
3. `validRuns_act_inv` gives a defined write, hence ownership of
   the address. `validRuns_observe_inv` gives a functional family
   and an owned subheap in it. Krishnaswami's agreements along
   frames then apply. The [first-segment bridge][bridge] supplies
   prefix validity and compares the complete regions. The general
   observe-discard theorem needs equivariance, no invention, W1
   and absence of defined empty steps. The standard heap supplies them.

The restriction itself is equivariant by `Pool.HasStart.smul`.
Krishnaswami’s [permutation law](krishnaswami-perm-runs.md) also
transports the resulting comparisons when the parts, trees and
reservations are renamed together.

The [client][test] also checks why the restriction matters. An unheld
full lock requiring two disjoint cells at the same address admits no
start. There even an empty observation family and two writes to an
unowned address pass run validity. The empty family fails on every
token-free heap. These examples rule out unconditional head inversion.

The [Silmaril proofs][proof] of 17 December 2026 adapt the decompositions
in Krishnaswami's `SC/Std/AxAgree` and `SC/Conc/LawAgree` to this
domain. The results cover two law premises. They do not establish
general read-only discard, totality, invariant safety or all of
`SatOrder`. No author release or inference rule changes.

## Reproduce

```sh
m=Silmaril.SSA.RunCong.StandardLaws.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunEffects.Return.Thms"
lake env lean -DwarningAsError=true Client.lean
lake env lean -DwarningAsError=true tests/ssa/run-cong/StandardLaws.lean
lake env leanchecker --fresh "$m"
```

The client prints the transitive axioms of both standard equations.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: krishnaswami-sound-runs.md
[ax]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/AxAgree/Defs.lean
[thms]: ../../../../Silmaril/SSA/RunCong/StandardLaws/Thms.lean
[start]: ../../../../Silmaril/SSA/RunCong/StandardLaws/Start/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunCong/StandardLaws/Agreement.lean
[bridge]: run-cong-choice.md#what-the-bridge-needs
[test]: ../../../../tests/ssa/run-cong/StandardLaws.lean
