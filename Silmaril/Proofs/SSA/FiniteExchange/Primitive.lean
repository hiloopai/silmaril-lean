module

public import Silmaril.SSA.FiniteExchange.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! Project the mixed-result square from a single instance of the note §4.7 rule. -/

@[expose] public section
namespace SSA.FiniteExchange
open Nom SepAlg Ref
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem Proofs.square_of_commute {f g : S.EOp}
    (v : Tm S .pure Γ (S.esrc f)) (u : Tm S .pure Γ (S.esrc g)) (P : Assn I Γ)
    (hc : AgreeReg
      (.op f v (.op g (u.ren Ren.wk) (.exit (.pair (.var (.s .z)) (.var .z)))))
      (.op g u (.op f (v.ren Ren.wk) (.exit (.pair (.var .z) (.var (.s .z)))))) P)
    (γ : I.env Γ) {p t w : W} (hp : p ∈ P.sat γ) (j : Join p t w) :
    Square I.M ⟨.inl f, I.val v γ⟩ ⟨.inl g, I.val u γ⟩ w := by
  have q := hc γ p hp t w j
  simp only [RTm.den, Model.val_ren, I.renEnv_wk (A := S.etrg f) γ, I.renEnv_wk (A := S.etrg g) γ] at q
  simp only [Model.val, Model.var] at q
  exact q

end SSA.FiniteExchange
