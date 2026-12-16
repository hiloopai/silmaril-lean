module

public import Silmaril.Calculi.SSABridge.TypedParallel.Defs
public import Silmaril.Calculi.SSABridge.Parallel.Thms
import Silmaril.Proofs.Calculi.SSABridge.Trees

/-! # Obtaining exact native typing evidence for the original signature -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

/-- Erasing the intermediate types recovers the ordinary compiler exactly. -/
theorem lower_eq_emit (t : SSA.Ref.RTm I Γ L P) :
    lower t = ((ordinary I).emit t).map Isotope.LetParIter.Institution.Expr.term :=
  Proofs.lower_eq_emit I t

/-- Tree preservation for the particular native derivation produced by the compiler. -/
theorem ordinary_den (t : SSA.Ref.RTm I Γ L P) {a : Typed (original S) (P.ext Γ) L.erase}
    (h : (ordinary I).emit t = some a) (γ : I.env (P.ext Γ)) :
    evaluate I a.typing (environment I γ) = packTree I (source I t γ) :=
  Proofs.ordinary_den I t h γ

end Silmaril.Calculi.SSABridge.Parallel
