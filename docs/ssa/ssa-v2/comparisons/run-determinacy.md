# When a one-way pool comparison gives equality on runs

[Neel Krishnaswami][notice] asks for outer determinacy in *ssa-v2*,
`notes/concurrent/theorems.md` T2–T3 at
`aec6fb553e800aebde68380dab7b86ef6da49fba`.
His [change of standard equality](../current.md#which-pool-equality)
adds possible joint deadlock at each observer state.

**The determinacy rule is sound for all five observations.**
Silmaril’s [new theorems][api] use the designated SC model with
equivariance, no invention of names, W1, locality and I0. Here I0 is
`∀ a w, I.mach.step a w ≠ some ∅`. A base action may fault.
Threads may still wait for a lock or join. [The standard heap][i0]
satisfies I0 for all five actions.

## What the choice equation buys

Start with the semantic equation `choice r t = t` at an exit `L`
and precondition `P`. It says that `r` refines `t`. Assume that
`r` has the nonblocking **effect** and `t` is total and has the
deterministic effect. Then `r = t` on runs, even when the choice
premise used only four observations.

| Theorem in `SSA.Designated` | Use |
| --- | --- |
| `Ref.Guarded.det_poolR_of_pool` | Start with choice in `EqSem.pool`. The effect and totality checks can use different label types. The conclusion uses `EqSem.poolR` at the original exit. |
| `Ref.Guarded.poolR_detSound` | Start with choice in `EqSem.poolR`. Supplies the exact `DetSound` predicate for `EffSem.std`, including the case where both effects promise nonblocking. |
| `SC.Std.detSoundR_std` | Specialize to the standard heap, at `SC.Std.poolEqR` in the historical designated namespace. |

**Why the fifth observation follows.** Lift I0 to the machine with
ghost actions using `Model.mt_not_blocked`. Silmaril’s earlier
[`det_pool_runs`][det] gives endpoint validity and two run
comparisons for every valuation, admitted part and supported set of
known names. Each comparison includes both `shows` and `stuck`.
The [proof][proof] uses both fields in both directions. For a
five-observation premise we can first forget stuckness. In general
the [reverse inclusion fails](../krishnaswami-pool-laws-r.md).

This settles a **semantic premise** of T2–T3. It assumes no equation
axioms or law table and does not transport derivations between tables.
Unrestricted [outer uniformity](uniform-reserve.md) is a different
premise. For a [divergent upper region](divergent-choice.md), the
conclusion can fail.

## Using the revised table

Krishnaswami proposed the switch at `a441ece4` and implemented it at
`34bc3cf80b02eafb96fb7b0a80c29d796183b95d`. The next three commits
change only notes. The [release at `aec6fb55`](../krishnaswami-run-order.md)
has Lean tree `667740e8bcf84b2e8f36f27b51e88b34d12e600b` and notes
tree `93ae875c1148a74282df9d614a417116c638c801`.

His T2–T3 theorems take a determinacy hypothesis when the outer rule
is enabled. [`poolEq_eq_poolEqR`][switch] identifies the new standard
equality with the earlier **five**-observation relation. Thus
`detSoundR_std` supplies the hypothesis directly. The derivation
must use the revised law table. Leaving out only outer `fixUnif`
allows all its laws, both inner effect transfers and `fixUnifN`.

```lean
module
import Silmaril.SSA.Refinement.Outer.Runs.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms

namespace SSA.RunOrder.SC.Std
open Designated.Ref Designated.SC
open Designated.SC.Std (thr specs eff effSem ax model detSoundR_std)
open SSA.Std (sigD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → SSA.Ref.CRuleD16 → Prop}

-- The semantics is the same five-observation object. The derivation below uses the new table.
example : (poolEq A).DetSound (effSem A) := detSoundR_std

-- T2 for regions and labels. All inner rules and outer determinacy remain available.
example (no : ¬ R true .fixUnif) {j : CEqJ (thr A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg true)) :
    j.Holds (poolEq A) :=
  CEq.sound_std (fun _ => detSoundR_std) (fun f => (no f).elim) d

-- T3. The SC conclusion tests blocking. The RA conclusion compares ordinary outcomes.
example (no : ¬ R true .fixUnif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr A).parts Γ k}
    {r t : CTm (thr A) Γ ξ k .reg} {P : CAssn (thr A) Γ}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg true L r t P)) :
    Pool.Fill.CtxEqR (model A).Mt (thr A).sem (regTy L P) ∅ (regFill r) (regFill t) ∧
    (SSA.RAV.overT A).CtxEq (thr A).sem (regTy L P) ∅ (regFill r) (regFill t) :=
  ⟨CEq.ctxEqR_std (fun _ => detSoundR_std) (fun f => (no f).elim) d,
    RunOrder.RAV.ctxEq_thr_std (fun _ => detSoundR_std) (fun f => (no f).elim) d⟩

end SSA.RunOrder.SC.Std
```

Save as `Switch.lean`. The RA conclusion is for the standard
non-atomic machine. It gives equality after erasing views and
timestamps. Neither RA blocking nor atomic operations enter that
observation.

```sh
lake build --wfail +Silmaril.SSA.Refinement.Outer.Runs.Thms \
  +Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Switch.lean
```

## Worked example · a missing effect at a shared lock

At half a lock, `n1L` waits to acquire, releases and returns.
`n1R` returns immediately. Krishnaswami proves the four-observation
choice equation and refutes the corresponding run inequality. The
client deduces that **no nonblocking effect** works for `n1L` at
these assertions. The [unit predicates](../krishnaswami-pool-laws-r.md)
of the choice cannot replace this effect.

```lean
module
import Silmaril.SSA.Refinement.Outer.Runs.Thms
import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.Stuck.Thms

namespace SSA.Designated.SC.Std
open _root_.SSA.Std _root_.SSA.Designated.Ref

variable {A : Type} [DecidableEq A] [Infinite A]

example : (poolEqR A).DetSound (effSem A) := detSoundR_std

-- N1. No grade promising nonblocking works for the waiting region.
example {δ : Fx} (nb : δ.has .nb) :
    ¬ CEffReg (effSem A) n1Ty n1L n1Pre δ := by
  intro low
  have ht : CValidRegT (n1Ty (𝔸 := A)) n1R n1Pre :=
    (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16
      specs_valid (eff_actValid A) (fun h => h.1 rfl) (fun h => h.2 rfl)
      (n1R_der (Ax := ax A) .tot)).1
  have endpoints : CEqReg (poolEqR A) n1Ty n1L n1R n1Pre :=
    Ref.Guarded.det_poolR_of_pool equivariantD16 noInventD16 Heap.w1 localActD16
      not_blocked low nb ht n1_eff trivial n1_le
  exact n1_not_leR (ceqReg_poolEqR_iff_le.mp endpoints).1

#print axioms Ref.Guarded.poolR_detSound
#print axioms detSoundR_std
end SSA.Designated.SC.Std
```

Save as `Det.lean` and run from the repository root.

```sh
m=Silmaril.SSA.Refinement.Outer.Runs.Thms
lake build --wfail +$m +Silmaril.SSA.KrishnaswamiPoolLawsR.Std.Stuck.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Det.lean
lake env leanchecker --fresh $m
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/Outer/Runs/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/Refinement/Outer/Runs.lean
[i0]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Std/ModelBlock/Thms.lean
[det]: outer-equations.md
[switch]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Compatibility/Standard/Thms.lean
