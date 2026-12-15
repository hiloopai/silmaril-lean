module

public import Silmaril.Calculi.SSABridge.Trees.Defs
import Silmaril.Proofs.Calculi.SSABridge.Trees

/-! # Full scheduled trees for Neel Krishnaswami's parallel label calculus -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy} (I : SSA.Ref.Model N S W)

/-- The two value interpretations produce exactly the same leaf. -/
theorem evaluate_value (v : SSA.Tm S .pure Γ A) (γ : I.env Γ) :
    evaluate I (parDerivation v) (environment I γ) = SSA.Tree.ret (pack I (I.val v γ)) :=
  Proofs.evaluate_value I v γ

/-- One exact native derivation works at every input. The equality compares
whole trees, with only the result carrier transported. -/
theorem lower_den (t : SSA.Ref.RTm I Γ L P) {c : Code S (P.ext Γ).length}
    (h : lower t = some c) :
    ∃ d : Isotope.Parallel.Derivation (Op S) .nil (context (P.ext Γ)) c (typeCode L.erase),
      ∀ γ, evaluate I d (environment I γ) = packTree I (source I t γ) :=
  Proofs.lower_den I t h

end Silmaril.Calculi.SSABridge.Parallel
