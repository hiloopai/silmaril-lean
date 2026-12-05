module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Exit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified.Thms

/-! # Proofs: the zero-block exit graph and the certified cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LetIter.LocallyNameless (HasType)
open LetIter.LocallyNameless renaming Equiv → IEquiv
open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

local notation "G0" => (Ctx.nil : Ctx Empty (Ty α))
local notation "X" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)

omit [HasTy Φ (Ty α)] in
theorem exitT_graphTm_eq [HasTy Φ (Ty α)] :
    graphTm (exitT Φ) (noRows α) = .case (.inl (.inl .unit)) (.bv 0) (.iter (.bv 0) (.abort (.bv 0))) := rfl

/-- The compiled zero-block program is the packed residual `inl ()`, by one
case reduction. -/
theorem exitT_cert_proof :
    IEquiv pe G0 .nil (graphTm (exitT Φ) (noRows α)) (Morphism.CaseIter.embed (residualTm (Φ := Φ)))
      (packedExitType (List.ofFn (exitTypes α))) := by
  rw [exitT_graphTm_eq]
  have iterT : HasType Φ G0 ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Silmaril.empty)
      (.iter (.bv 0) (.abort (.bv 0))) X := .iter .bv (.abort .bv)
  exact (IEquiv.caseBetaL (B := Silmaril.empty) (.inl .unit) (.bv : HasType Φ G0 (BoundCtx.nil.snoc X) _ X)
    iterT).trans (IEquiv.letEta (.inl .unit))

theorem loopT_exitT_iterAbortEquiv_proof :
    LetIter.LocallyNameless.AbortEquiv pe G0 .nil (graphTm (loopT Φ) (rowTypes α))
      (graphTm (exitT Φ) (noRows α)) (packedExitType (List.ofFn (exitTypes α))) :=
  .equiv ((loopT_cert pe).trans (exitT_cert_proof pe).symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
