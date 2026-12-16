module

public import Silmaril.SSA.RepresentationHavoc.Actions.Defs

import Silmaril.Proofs.SSA.RepresentationHavoc.Actions

/-! Applying semantic H2 to Neel Krishnaswami’s action implementations. -/

public section

namespace SSA.Ref.RepresentationHavoc

open Nom SepAlg ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable {F : Syntax I}

/-- The target call sequences the image prefix and translated continuation. -/
theorem image_den (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (r : RTm I (S.etrg f :: Γ) l .reg)
    (γ : I.env Γ) :
    (F.term (.op f v r)).den γ =
      Tree.bind (imageStep F f v γ) ((RTm.lam (F.term r)).den γ) :=
  Proofs.image_den f v r γ

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hE hI hW

/-- Induction over a certificate yields simulation of the entire translated region. -/
theorem chain_tracks {P Q : Assn I Γ} {L D : LTyR I Γ l} {r : RTm I Γ l .reg}
    (h : Chain F P Q L D r) (γ : I.env Γ) :
    Tracks I (P.sat γ) (Q.sat γ) (L.at γ) (D.at γ) (r.den γ) ((F.term r).den γ) :=
  Proofs.chain_tracks hE hI hW h γ

theorem Chain.implements {P Q : Assn I Γ} {L D : LTyR I Γ l} {r : RTm I Γ l .reg}
    (h : Chain F P Q L D r) : Implements P Q D r (F.term r) :=
  fun γ => tracks_simulates hW (chain_tracks hE hI hW h γ)

/-- H2 with only local call obligations. The source equation can be proved by any means. -/
theorem chainEq {P Q : Assn I Γ} {L D : LTyR I Γ l} {r s : RTm I Γ l .reg}
    (prec : Precise D) (eq : EqReg L r s P) (a : Chain F P Q L D r) (b : Chain F P Q L D s) :
    EqReg (represented L D) ((F.term r).ssubst (eta D)) ((F.term s).ssubst (eta D)) (P.star Q) :=
  regionEq hE hI hW prec eq (Chain.implements hE hI hW a) (Chain.implements hE hI hW b)

variable {U : Specs I} {E : EffAlg I} (hW2 : NomSepAlg.W2 𝔸 W)
    (sp : ∀ f, (U.sp f).Valid (U.fresh f))
    (ax : ∀ {Δ : Ctx S} {m : S.LTy} (K : LTyR I Δ m) (a b : RTm I Δ m .reg) (T : Assn I Δ),
      U.ax K a b T → EqReg K a b T)
include hW2 sp ax

/-- Sound source derivations suffice. No axiom about the target action images is required. -/
theorem derivedRegion {P Q : Assn I Γ} {L D : LTyR I Γ l} {r s : RTm I Γ l .reg}
    (prec : Precise D) (eq : Der U E (.eqReg L r s P))
    (rt : Implements P Q D r (F.term r)) (su : Implements P Q D s (F.term s)) :
    EqReg (represented L D) ((F.term r).ssubst (eta D)) ((F.term s).ssubst (eta D)) (P.star Q) :=
  regionEq hE hI hW prec (Der.sound hE hI hW hW2 sp ax eq) rt su

/-- The corresponding semantic image of a derived label equation. -/
theorem derivedLabel {M N : LTyR I Γ k} {L D : LTyR I Γ l} {r s : RTm I Γ l (.lab k)}
    (prec : Precise D) (eq : Der U E (.eqLab L r s M))
    (rt : ImplementsLab M N D r (F.term r)) (su : ImplementsLab M N D s (F.term s)) :
    EqLab (represented L D) ((F.term r).ssubst (eta D)) ((F.term s).ssubst (eta D))
      (represented M N) :=
  labelEq hE hI hW prec (Der.sound hE hI hW hW2 sp ax eq) rt su

end SSA.Ref.RepresentationHavoc
