module

public import Silmaril.SSA.RepresentationHavoc.Actions.Defs

public section

namespace SSA.Ref.RepresentationHavoc.Proofs

open Nom SepAlg ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable {F : Syntax I}

private theorem image_supported (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (imageStep F f v γ) := by
  unfold imageStep
  cases F.body f with
  | none => exact supports_act (F.value v) γ
  | some b => exact RTm.supports_den _ γ

theorem image_den (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (r : RTm I (S.etrg f :: Γ) l .reg)
    (γ : I.env Γ) :
    (F.term (.op f v r)).den γ =
      Tree.bind (imageStep F f v γ) ((RTm.lam (F.term r)).den γ) := by
  change (call (F.body f) (F.value v) (F.term r)).den γ = _
  unfold imageStep
  cases F.body f <;> rfl

private theorem at_lift {A : S.Ty} (L : LTyR I Γ l) (γ : I.env Γ) (x : I.ty A) :
    (L.wk (A := A)).at (γ, x) = L.at γ :=
  funext fun y => LTyR.at_wk L (γ, x) y

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hE hI hW

theorem chain_tracks {P Q : Assn I Γ} {L D : LTyR I Γ l} {r : RTm I Γ l .reg}
    (h : Chain F P Q L D r) (γ : I.env Γ) :
    Tracks I (P.sat γ) (Q.sat γ) (L.at γ) (D.at γ) (r.den γ) ((F.term r).den γ) := by
  induction h with
  | exit v val pub priv =>
    change Tracks _ _ _ _ _ (Tree.ret (I.val v γ)) (Tree.ret (I.val (F.value v) γ))
    rw [← val γ]
    exact fun a ha b hb _ u w j j' => ⟨_, a, b, u, w, pub γ ha, priv γ hb, j, j',
      Machine.outIs_ret _ _, Machine.outIs_ret _ _⟩
  | @op Γ l P Q L D f v R B r step next ih =>
    rw [image_den]
    refine tracks_bind hE hI hW (supports_act v γ) (image_supported f v γ)
      ((RTm.lam r).funSupports_den γ) ((RTm.lam (F.term r)).funSupports_den γ) (step γ) ?_
    intro x
    have m := ih (γ, x)
    rw [at_lift, at_lift] at m
    exact m
  | @let_ Γ l A P Q L D v r val next ih =>
    change Tracks _ _ _ _ _ (r.den (γ, I.val v γ)) ((F.term r).den (γ, I.val (F.value v) γ))
    rw [← val γ]
    have m := ih (γ, I.val v γ)
    rw [at_lift, at_lift] at m
    exact fun a ha => m a ⟨ha, rfl⟩

end SSA.Ref.RepresentationHavoc.Proofs
