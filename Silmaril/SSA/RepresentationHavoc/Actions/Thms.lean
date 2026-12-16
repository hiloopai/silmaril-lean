module

public import Silmaril.SSA.RepresentationHavoc.Actions.Defs
public import Silmaril.SSA.ImplementationMaps.Rules.Thms
import Silmaril.Proofs.SSA.RepresentationHavoc.Derivation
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

section Semantic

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

end Semantic

variable {E T : EffAlg I} {G : Effects F E T} {U V : Specs I}

/-- Syntactic up-to-intro, with the typing premises of stoup-β supplied explicitly. -/
theorem introAfter {L : LTyR I Γ l} {M : LTyR I Γ k} {P : Assn I Γ}
    {r s : RTm I Γ k .reg} {z : RTm I Γ l (.lab k)} {a b a' b' : T.E Γ}
    (hz : Der V T (.lab .part L z M)) (hr : Der V T (.reg .part M r P a))
    (hs : Der V T (.reg .part M s P b)) (hr' : Der V T (.reg .part L (r.ssubst z) P a'))
    (hs' : Der V T (.reg .part L (s.ssubst z) P b')) (eq : Der V T (.eqReg M r s P)) :
    Der V T (.eqReg L (r.ssubst z) (s.ssubst z) P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg hz hr) hr'))
    (.transReg (.congSletReg (.reflLab hz) eq) (.stoupBetaReg (.sletReg hz hs) hs'))

/-- Prefix a target derivation that holds only after substitution. The stoup is weakened
under the result binder, including for expanded actions. No exact axiom map is needed. -/
theorem opAfter (H : Actions G U V) (K : Logic F) {L : LTyR I Γ l} {f : S.EOp}
    {v w : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (U.sp f).G)
    {r s : RTm I (S.etrg f :: Γ) k .reg} {Z : Assn I Γ} (z : RTm I Γ l (.lab k))
    (hv : I.ValEq v w)
    (hr : Der V T (.eqReg L.wk ((F.term r).ssubst z.wk) ((F.term s).ssubst z.wk)
      ((F.assn ((U.sp f).postAt v e)).star Z.wk))) :
    Der V T (.eqReg L ((F.term (.op f v r)).ssubst z) ((F.term (.op f w s)).ssubst z)
      ((F.assn ((U.sp f).preAt v e)).star Z)) :=
  Proofs.opAfter H K e z hv hr

/-- Derivable up-to-use in the pinned calculus. The separate typing premises discharge
the stoup-β side conditions. Specialize z to eta D. -/
theorem useAfter {L : LTyR I Γ l} {M : LTyR I Γ k} {P : Assn I Γ}
    {r s : RTm I Γ k .reg} {z : RTm I Γ k (.lab k)} {c : RTm I Γ l (.lab k)}
    {a b a' b' : T.E Γ} (hz : Der V T (.lab .part M z M)) (hc : Der V T (.lab .part L c M))
    (hzc : Der V T (.lab .part L (z.ssubst c) M)) (ignores : Der V T (.eqLab L c (z.ssubst c) M))
    (hr : Der V T (.reg .part M r P a)) (hs : Der V T (.reg .part M s P b))
    (hr' : Der V T (.reg .part M (r.ssubst z) P a')) (hs' : Der V T (.reg .part M (s.ssubst z) P b'))
    (eq : Der V T (.eqReg M (r.ssubst z) (s.ssubst z) P)) :
    Der V T (.eqReg L (.slet c r) (.slet c s) P) :=
  Proofs.useAfter hz hc hzc ignores hr hs hr' hs' eq

/-- Compose two up-to equations. Only the first translated continuation after the
final reset must absorb the intermediate reset. -/
theorem sletAfter {m : S.LTy} {L : LTyR I Γ l} {M : LTyR I Γ k} {P : Assn I Γ}
    {r s : RTm I Γ k .reg} {c d : RTm I Γ m (.lab k)}
    {z : RTm I Γ k (.lab k)} {w : RTm I Γ l (.lab m)} {a b a' b' : T.E Γ}
    (hz : Der V T (.lab .part M z M)) (hc : Der V T (.lab .part L ((F.term c).ssubst w) M))
    (hzc : Der V T (.lab .part L (z.ssubst ((F.term c).ssubst w)) M))
    (ignores : Der V T (.eqLab L ((F.term c).ssubst w) (z.ssubst ((F.term c).ssubst w)) M))
    (hr : Der V T (.reg .part M (F.term r) P a)) (hs : Der V T (.reg .part M (F.term s) P b))
    (hr' : Der V T (.reg .part M ((F.term r).ssubst z) P a'))
    (hs' : Der V T (.reg .part M ((F.term s).ssubst z) P b'))
    (reg : Der V T (.eqReg M ((F.term r).ssubst z) ((F.term s).ssubst z) P))
    (lab : Der V T (.eqLab L ((F.term c).ssubst w) ((F.term d).ssubst w) M)) :
    Der V T (.eqReg L ((F.term (.slet c r)).ssubst w) ((F.term (.slet d s)).ssubst w) P) :=
  .transReg (useAfter hz hc hzc ignores hr hs hr' hs' reg) (.congSletReg lab (.reflReg hs))

end SSA.Ref.RepresentationHavoc
