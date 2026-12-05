module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms

/-! # Proofs: an inlined row reading a capture -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample

open LetIter.LocallyNameless renaming Tm → ITm
open RunExample (PollOp)
open InlineExample (exitTy)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitTy)

/-- The inlined row: the tail reads the capture as `bv 6`, below the first
segment's binders, the tail's parameter and its own binders. -/
theorem capG_row0 : capG.block 0 =
    .let₁ (.op .poll .unit) (.case (.bv 0)
      (.let₁ .unit (.let₁ (.op .poll .unit) (.case (.bv 0) (.case (.bv 6) (.br 1 .unit) (.br 0 .unit)) (.br 2 .unit))))
      (.br 2 .unit)) := rfl

/-- The specialized graph at `ρ`. -/
abbrev capSpec (ρ : BoundEnv (CVal Unit PollOp) capβ) : CertGraph Unit PollOp exitTy := capC.spec capβ_enum ρ

/-- Its one progress step. -/
abbrev capStep (ρ : BoundEnv (CVal Unit PollOp) capβ) : CertGraph Unit PollOp exitTy := (capSpec ρ).step _ _ rfl

theorem capStep_g (ρ : BoundEnv (CVal Unit PollOp) capβ) : (capStep ρ).g = capSplit.bsubst (valσ capβ ρ) := by
  have hb : (capStep ρ).g.block = (capSplit.bsubst (valσ capβ ρ)).block := funext fun j => by fin_cases j <;> rfl
  have he : (capStep ρ).g.entry = (capSplit.bsubst (valσ capβ ρ)).entry := rfl
  revert hb he
  generalize (capStep ρ).g = g₁
  generalize capSplit.bsubst (valσ capβ ρ) = g₂
  cases g₁; cases g₂
  intro hb he
  cases hb; cases he; rfl

theorem capStep_R (ρ : BoundEnv (CVal Unit PollOp) capβ) : (capStep ρ).R = splitR := by
  funext j
  fin_cases j <;> rfl

/-- At every valuation, the specialized graph is natively its specialized split form. -/
theorem capStep_equiv (ρ : BoundEnv (CVal Unit PollOp) capβ) :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (capG.bsubst (valσ capβ ρ)) capR) (graphTm (capSplit.bsubst (valσ capβ ρ)) splitR) PE := by
  have h : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (capSpec ρ).g (capSpec ρ).R) (graphTm (capStep ρ).g (capStep ρ).R) PE :=
    CertGraph.step_equiv' _ _ _ rfl
  rw [capStep_g, capStep_R] at h
  exact h

/-- **The open graph is valid against its hand-split form.** -/
theorem capG_split_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed)
      (FiniteCFG.HasType.erase capSplitW.typed) :=
  capW.regionValidity_of_valuations capSplitW _ _ capβ_enum fun ρ => by
    show LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ capβ ρ j)) (graphTm capG capR))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ capβ ρ j)) (graphTm capSplit splitR)) PE
    rw [graphTm_bsubst', graphTm_bsubst']
    exact .equiv (capStep_equiv ρ)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample
