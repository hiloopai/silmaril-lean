module

public import Silmaril.SSA.MixedDesignations.Model.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDesignations
open Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} (I : Interpretation 𝔸 B W)

private theorem pack_var : ∀ {Γ : Ctx S} {A : S.Ty} (v : Var Γ A) (γ : I.env Γ),
    (pack I).var v γ = I.var v γ
  | _, _, .z, _ => rfl
  | _, _, .s v, γ => pack_var v γ.1

theorem pack_val : ∀ {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ),
    (pack I).val v γ = I.val v γ
  | _, _, .var x, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_var I]
  | _, _, .pop p a, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a]
  | _, _, .let_ a b, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a, pack_val b]
  | _, _, .unit, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val]
  | _, _, .pair a b, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a, pack_val b]
  | _, _, .letpair a b, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a, pack_val b]
  | _, _, .inl a, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a]
  | _, _, .inr a, γ => by
    simp only [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a]
  | _, _, .case a b c, γ => by
    rw [Guarded.Ref.Interpretation.val, Interpretation.val, pack_val a]
    cases I.val a γ <;> simp only <;> apply pack_val
  | _, _, .abort a, γ => (I.val a γ).elim

end Silmaril.Proofs.SSA.MixedDesignations
