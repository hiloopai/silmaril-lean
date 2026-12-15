module

public import Silmaril.Calculi.SSABridge.Image.Thms
public import Silmaril.Calculi.SSABridge.Regions.Defs
import Silmaril.Proofs.Calculi.SSABridge.Regions

/-! # Neel Krishnaswami's λ_iter and the operational observations of λSSA

These theorems compare native executions. They allow nondeterministic and
stateful primitive relations. They make no equation-soundness assumption
about those relations.
-/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope Isotope.Morphism
open Isotope.SSA.FiniteSum (sumTy)

universe u v

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}
  {r : LambdaSSA.Region (Op S)}

theorem toRegion_typed (a : SSA.Tm S ε Γ A) :
    (toRegion a).HasType (context Γ).toList [typeCode A] :=
  SSAIter.compileSingle_hasType (toIter_typed a)

theorem toRegion_scoped (a : SSA.Tm S ε Γ A) : (toRegion a).Scoped 1 Γ.length :=
  SSAIter.compileSingle_scoped (toIter a)

/-- Full abstraction for the native observations on the two translations. -/
theorem toRegion_obs_iff (a b : SSA.Tm S ε Γ A) :
    LambdaSSA.Region.Obs.{0, u, v} (toRegion a) (toRegion b) ↔
      LetIter.LocallyNameless.Tm.Obs.{0, u, v, 0} (toIter a) (toIter b) :=
  SSAIter.compileSingle_obs_iff _ _

/-- Every exactly typed single-exit region has an observationally equal λ_iter compilation. -/
theorem region_representable (hr : r.HasType (context Γ).toList [typeCode A]) :
    ∃ a : SSA.Tm S .imp Γ A, LambdaSSA.Region.Obs.{0, u, v} (toRegion a) r :=
  Proofs.region_representable hr

/-- For arbitrarily many ordered exits, compile to a packed sum and dispatch its tag. -/
theorem exits_representable {k : Nat} (L : Fin k → Silmaril.Ty S.Base)
    (hr : r.HasType (context Γ).toList (List.ofFn L)) :
    ∃ a : SSA.Tm S .imp Γ (sourceType (sumTy L)),
      LambdaSSA.Region.Obs.{0, u, v} (SSAIter.decode k (toIter a)) r :=
  Proofs.exits_representable L hr

variable {α : Type u} {σ : Type v}
  {instr : Op S → Value α → σ → Value α → σ → Prop}
  {env : LambdaSSA.Semantics.Env α} {bound : LetIter.Semantics.BoundEnv α Γ.length}
  {s s' : σ}

theorem toRegion_eval_iff (a : SSA.Tm S ε Γ A) (h : CaseSSA.EnvAgrees env bound)
    {label : Nat} {out : Value α} :
    LambdaSSA.Semantics.Region.Eval instr env (toRegion a) s label out s' ↔
      label = 0 ∧ LetIter.Semantics.Eval instr Empty.elim bound (toIter a) s out s' :=
  SSAIter.compileSingle_eval_iff h

theorem toRegion_fault_iff (a : SSA.Tm S ε Γ A) (h : CaseSSA.EnvAgrees env bound)
    {faults : Op S → Value α → σ → σ → Prop} :
    LambdaSSA.Semantics.Region.Fault instr faults env (toRegion a) s s' ↔
      LetIter.Semantics.Fault instr faults Empty.elim bound (toIter a) s s' :=
  SSAIter.compileSingle_fault_iff h

theorem toRegion_diverges_iff (a : SSA.Tm S ε Γ A) (h : CaseSSA.EnvAgrees env bound)
    {prim : Op S → Value α → σ → Prop} :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env (toRegion a) s) ↔
      LetIter.Semantics.External.Diverges instr Empty.elim prim (.term bound (toIter a) s) :=
  SSAIter.compileSingle_diverges_iff h

end Silmaril.Calculi.SSABridge
