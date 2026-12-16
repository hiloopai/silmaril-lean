module

public import Silmaril.SSA.DataImplementation.Image.Thms

/-! Interpret a source sort at its target image, up to equivariant bijection. -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The base may be taken literally at its image. Allow recoding its elements
by a bijection. Products and sums are always decoded componentwise. -/
def decode {F : Image S T} {b : S.Base → Type} {c : T.Base → Type}
    (d : ∀ X, TyDen c (F.base X) ≃ b X) : (A : S.Ty) → TyDen c (F.ty A) ≃ TyDen b A
  | .base X => d X
  | .unit => .refl _
  | .zero => .refl _
  | .prod A B => (decode d A).prodCongr (decode d B)
  | .sum A B => (decode d A).sumCongr (decode d B)

/-- A target interpretation of the data part of a source theory.
Names are shared. No relation on the two machines is needed for proof transport. -/
structure Values (F : Image S T) (I : Model 𝔸 S W) (J : Model 𝔸 T W) where
  base : ∀ X, J.ty (F.base X) ≃ I.base X
  equivariant : ∀ X (π : FinPerm 𝔸) a, base X (π • a) = π • base X a
  loc : F.base I.loc = .base J.loc
  name : ∀ n, base I.loc (loc.symm ▸ J.ofName n) = I.ofName n
  pop : ∀ p x, decode (F := F) base (S.ptrg p) (J.val (F.pop p) ((), x)) =
    I.pop p (decode (F := F) base (S.psrc p) x)

namespace Values

variable {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)

abbrev ty (A : S.Ty) : J.ty (F.ty A) ≃ I.ty A := decode (F := F) V.base A

def env : (Γ : Ctx S) → J.env (F.ctx Γ) ≃ I.env Γ
  | [] => .refl _
  | A :: Γ => (env Γ).prodCongr (V.ty A)

def lab : (l : S.LTy) → J.lab (F.lab l) ≃ I.lab l
  | .arr A => V.ty A
  | .top => .refl _
  | .prod l k => (lab l).sumCongr (lab k)

end Values
end SSA.Ref.DataImplementation
