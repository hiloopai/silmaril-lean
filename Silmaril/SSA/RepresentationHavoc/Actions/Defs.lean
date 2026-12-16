module

public import Silmaril.SSA.ImplementationMaps.Syntax.Thms
public import Silmaril.SSA.RepresentationHavoc.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! Local simulation rules for the actual action implementation map of
Neel Krishnaswami's λ_lab. These certificates concern one program at a time. -/

@[expose] public section

namespace SSA.Ref.RepresentationHavoc

open ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- The action image without its caller. A retained primitive uses the mapped
argument. An installed body runs once in the target language. -/
noncomputable def imageStep (F : Syntax I) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (γ : I.env Γ) : I.T (I.ty (S.etrg f)) :=
  match F.body f with
  | none => I.act f (I.val (F.value v) γ)
  | some b => (b.subst (argument (F.value v))).den γ

/-- A finite certificate for an action chain, with separate public and private
assertions at each program point. The leaves ask only for pure facts or a
simulation of a single call. The body of a call need not be straight-line. -/
inductive Chain (F : Syntax I) : {Γ : Ctx S} → {l : S.LTy} →
    Assn I Γ → Assn I Γ → LTyR I Γ l → LTyR I Γ l → RTm I Γ l .reg → Prop
  | exit {Γ : Ctx S} {A : S.Ty} {P Q : Assn I Γ} {L D : LTyR I Γ (.arr A)} (v : Tm S .pure Γ A)
      (val : I.ValEq v (F.value v))
      (pub : ∀ γ, P.sat γ ⊆ L.at γ (I.val v γ))
      (priv : ∀ γ, Q.sat γ ⊆ D.at γ (I.val v γ)) :
      Chain F P Q L D (.exit v)
  | op {Γ : Ctx S} {l : S.LTy} {P Q : Assn I Γ} {L D : LTyR I Γ l}
      (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
      {R B : Assn I (S.etrg f :: Γ)} {r : RTm I (S.etrg f :: Γ) l .reg}
      (step : ∀ γ, Tracks I (P.sat γ) (Q.sat γ) (fun x => R.sat (γ, x)) (fun x => B.sat (γ, x))
        (I.act f (I.val v γ)) (imageStep F f v γ))
      (next : Chain F R B L.wk D.wk r) :
      Chain F P Q L D (.op f v r)
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {P Q : Assn I Γ} {L D : LTyR I Γ l} (v : Tm S .pure Γ A)
      {r : RTm I (A :: Γ) l .reg} (val : I.ValEq v (F.value v))
      (next : Chain F (P.wk.and (Assn.eqTop v)) Q.wk L.wk D.wk r) :
      Chain F P Q L D (.let_ v r)

end SSA.Ref.RepresentationHavoc
