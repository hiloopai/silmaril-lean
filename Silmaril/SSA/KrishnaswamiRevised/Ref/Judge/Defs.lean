module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W}

/-! ### Subtyping -/

/-- `Γ ⊢ L ≤ M` (note 3.4).  The assertion of a label is contravariant and its effect is
covariant.  The effect of a label type is its meaning, so the premise on the effects is that
every predicate of `φ'` holds of `φ`. -/
inductive SubDRev : {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → Prop
  | arr {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)} {φ φ' : Fx} : Q.Entails P → φ.le φ' →
      SubDRev (.arr A P φ) (.arr A Q φ')
  /-- A label that cannot be entered is above every label of its shape, whatever its effect
  (note 3.4, by (F9)). -/
  | bot {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)} {φ φ' : Fx} : Q.Entails .bot →
      SubDRev (.arr A P φ) (.arr A Q φ')
  | prod {Γ : Ctx S} {l m : S.LTy} {L L' : LTyR I Γ l} {M M' : LTyR I Γ m} : SubDRev L L' →
      SubDRev M M' → SubDRev (.prod L M) (.prod L' M')
  | top {Γ : Ctx S} : SubDRev (Γ := Γ) .top .top

end Ref

end SSA
