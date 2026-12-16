module

public import Silmaril.SSA.DataImplementation.Syntax.Defs

import Silmaril.Proofs.SSA.DataImplementation.Syntax

/-! Renaming and both substitutions on the refined judgment. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}


variable (V : Values F I J) (C : Calls F J) {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem assn_ren (P : Assn I Γ) (ρ : Ren Γ Δ) :
    V.assn (P.ren ρ) = (V.assn P).ren (F.ren ρ) :=
  Proofs.assn_ren V P ρ

theorem assn_substS (P : Assn I Γ) (σ : Subst Γ Δ) :
    V.assn (P.substS σ) = (V.assn P).substS (F.sub σ) :=
  Proofs.assn_substS V P σ

theorem term_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    V.term C (t.ren ρ) = (V.term C t).ren (F.ren ρ) :=
  Proofs.term_ren V C t ρ

theorem term_subst (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    V.term C (t.subst σ) = (V.term C t).subst (F.sub σ) :=
  Proofs.term_subst V C t σ

theorem term_ssubst (t : RTm I Γ l p) (θ : RTm I Γ k (.lab l)) :
    V.term C (t.ssubst θ) = (V.term C t).ssubst (V.term C θ) :=
  Proofs.term_ssubst V C t θ

end SSA.Ref.DataImplementation.Values
