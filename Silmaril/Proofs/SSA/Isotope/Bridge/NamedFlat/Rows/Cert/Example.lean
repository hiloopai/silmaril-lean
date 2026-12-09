module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Cert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs

/-! # Proofs: the two-request RTL table -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CertExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open ObserveExample (N)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem twoReqR_elaborateCaptures : elaborateCaptures twoReqR [N 9] ![N 7] = some twoReqG := by
  have h : ∃ g, elaborateCaptures twoReqR [N 9] ![N 7] = some g ∧ g.entry = twoReqG.entry ∧
      ∀ j, g.block j = twoReqG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem splitR_elaborateCaptures : elaborateCaptures splitR [N 9] ![N 7] = some splitG := by
  have h : ∃ g, elaborateCaptures splitR [N 9] ![N 7] = some g ∧ g.entry = splitG.entry ∧
      ∀ j, g.block j = splitG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  rw [hg]
  congr 1
  cases g
  exact (LambdaSSA.FiniteCFG.mk.injEq _ _ _ _).mpr ⟨he, funext hb⟩

theorem twoReqR_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) twoReqR := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

theorem splitR_readOnly : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) splitR := by
  unfold CFG.Cyclic.Captures.ReadOnly
  decide

/-- `twoReqR` is a genuinely multi-request table. -/
theorem twoReqR_not_oneRequest : twoReqR.oneRequestBlocks = false := rfl

theorem splitR_oneRequest : splitR.oneRequestBlocks = true := rfl

/-- The elaborated two-request block: the tail reads `x` as `bv 5` and returns `p` as `bv 2`. -/
theorem twoReqG_row0 : twoReqG.block 0 =
    .let₁ (.op .poll .unit) (.let₁ (.bv 0) (.let₁ (.op .poll .unit) (.case (.bv 0)
      (.case (.bv 5) (.br 1 .unit) (.br 0 .unit)) (.br 2 (.bv 2))))) := rfl

/-- The specialized certificate at `ρ`, and its progress step. -/
abbrev twoSpec (ρ : BoundEnv (CVal Unit PollOp) capCtx) : CertGraph Unit PollOp exitD := twoReqC.spec capCtx_enum ρ

abbrev twoStep (ρ : BoundEnv (CVal Unit PollOp) capCtx) : CertGraph Unit PollOp exitD := (twoSpec ρ).step _ _ rfl

theorem twoStep_g (ρ : BoundEnv (CVal Unit PollOp) capCtx) : (twoStep ρ).g = splitG.bsubst (valσ capCtx ρ) := by
  have hb : (twoStep ρ).g.block = (splitG.bsubst (valσ capCtx ρ)).block := funext fun j => by fin_cases j <;> rfl
  have he : (twoStep ρ).g.entry = (splitG.bsubst (valσ capCtx ρ)).entry := rfl
  revert hb he
  generalize (twoStep ρ).g = g₁
  generalize splitG.bsubst (valσ capCtx ρ) = g₂
  cases g₁; cases g₂
  intro hb he
  cases hb; cases he; rfl

theorem twoStep_R (ρ : BoundEnv (CVal Unit PollOp) capCtx) : (twoStep ρ).R = splitRows := by
  funext j
  fin_cases j <;> rfl

theorem twoStep_equiv (ρ : BoundEnv (CVal Unit PollOp) capCtx) :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (twoReqG.bsubst (valσ capCtx ρ)) twoRows) (graphTm (splitG.bsubst (valσ capCtx ρ)) splitRows) PE := by
  have h : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (twoSpec ρ).g (twoSpec ρ).R) (graphTm (twoStep ρ).g (twoStep ρ).R) PE :=
    CertGraph.step_equiv' _ _ _ rfl
  rw [twoStep_g, twoStep_R] at h
  exact h

/-- The compiled regions are valid, by derivation at every valuation. -/
theorem twoReq_split_valid :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase twoReqW.typed)
      (LambdaSSA.FiniteCFG.HasType.erase splitW.typed) :=
  twoReqW.regionValidity_of_valuations splitW _ _ capCtx_enum fun ρ => by
    show LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ capCtx ρ j)) (graphTm twoReqG twoRows))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ capCtx ρ j)) (graphTm splitG splitRows)) PE
    rw [graphTm_bsubst', graphTm_bsubst']
    exact .equiv (twoStep_equiv ρ)

end Silmaril.Isotope.Bridge.NamedFlat.CertExample
