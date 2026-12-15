module

public import Silmaril.Calculi.SSABridge.Parallel.Defs
public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.Calculi.SSABridge.Labels.Thms

/-! Agreement on the ordinary λ_lab fragment. -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope.LetParIter

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} (I : SSA.Ref.Model N S W)

theorem lower_ofLab (t : SSA.LTm S Γ L P) :
    lower (ofLab I t) = some (toParIter t.D) := by
  induction t <;>
    simp only [ofLab, lower, SSA.LTm.D, *, toParIter, toIter, index,
      toIter_substTop, toIter_subst₁, toIter_wk₁, toIter_up, Isotope.LetParIter.embed,
      Isotope.LetParIter.embed_instantiate, Isotope.LetParIter.embed_underBinder] <;> try rfl
  case slet Γ L M P _ _ _ _ =>
    cases P <;> simp [sequence, toIter, Isotope.LetParIter.embed, toIter_wk₁]

end Silmaril.Calculi.SSABridge.Parallel.Proofs
