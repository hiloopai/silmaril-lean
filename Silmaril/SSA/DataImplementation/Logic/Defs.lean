module

public import Silmaril.SSA.DataImplementation.Syntax.Thms

/-! # Logical side conditions at the translated types -/

@[expose] public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

/-- Availability after allocating a name, with the location type written as its image. -/
def AvailAt {N A : T.Ty} {Γ : Ctx T} (h : N = .base J.loc) (P : Assn J (A :: N :: Γ)) : Prop :=
  (show Assn J (A :: .base J.loc :: Γ) from h ▸ P).AvailNu

namespace Values

variable (V : Values F I J) {Γ : Ctx S} {A : S.Ty}

theorem and (P Q : Assn I Γ) : V.assn (P.and Q) = (V.assn P).and (V.assn Q) := rfl

theorem or (P Q : Assn I Γ) : V.assn (P.or Q) = (V.assn P).or (V.assn Q) := rfl

theorem star (P Q : Assn I Γ) : V.assn (P.star Q) = (V.assn P).star (V.assn Q) := rfl

theorem wk (P : Assn I Γ) : V.assn (P.wk (A := A)) = (V.assn P).wk := rfl

theorem top : V.assn (Assn.top (Γ := Γ)) = .top := rfl

theorem bot : V.assn (Assn.bot (Γ := Γ)) = .bot := rfl

theorem emp : V.assn (Assn.emp (Γ := Γ)) = .emp := rfl

theorem singleton {P : Assn I Γ} (h : ∀ γ, (P.sat γ).Subsingleton) :
    ∀ γ, ((V.assn P).sat γ).Subsingleton := fun γ => h (V.env Γ γ)

end Values
end SSA.Ref.DataImplementation
