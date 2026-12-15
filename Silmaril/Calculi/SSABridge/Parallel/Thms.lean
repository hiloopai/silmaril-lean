module

public import Silmaril.Calculi.SSABridge.Trees.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Thms
import Silmaril.Proofs.Calculi.SSABridge.Parallel
import Silmaril.Proofs.Calculi.SSABridge.ParallelSubst

/-! # Neel Krishnaswami's parallel regions, labels and native substitution -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy} (I : SSA.Ref.Model N S W)

/-- Every ordinary label or region compiles, with exactly Neel's translation. -/
theorem lower_ofLab (t : SSA.LTm S Γ L P) :
    lower (ofLab I t) = some (toParIter t.D) :=
  Proofs.lower_ofLab I t

theorem lower_typed (t : SSA.Ref.RTm I Γ L P) {c : Code S (P.ext Γ).length}
    (h : lower t = some c) :
    Isotope.Parallel.HasType (Op S) .nil (context (P.ext Γ)) c (typeCode L.erase) := by
  obtain ⟨d, _⟩ := lower_den I t h
  exact ⟨d⟩

/-- Literal capture-avoiding substitution, preserving failure as well as success. -/
theorem lower_subst (t : SSA.Ref.RTm I Γ L P) (σ : SSA.Subst Γ Δ) :
    lower (t.subst σ) = (lower t).map (fun a => a.bsubst (values (P.extSubst σ))) :=
  Proofs.lower_subst t σ

end Silmaril.Calculi.SSABridge.Parallel
