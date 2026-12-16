module

public import Silmaril.SSA.RepresentationHavoc.Actions.Defs
public import Silmaril.SSA.ImplementationMaps.Rules.Thms

public section

namespace SSA.Ref.RepresentationHavoc.Proofs

open Nom SepAlg ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable {F : Syntax I} {E T : EffAlg I} {G : Effects F E T} {U V : Specs I}

private theorem call_subst {f : S.EOp} (b : Option (Body I f)) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) k .reg) (z : RTm I Γ l (.lab k)) :
    (call b v r).ssubst z = call b v (r.ssubst z.wk) := by
  cases b <;> rfl

theorem opAfter (H : Actions G U V) (K : Logic F) {L : LTyR I Γ l} {f : S.EOp}
    {v w : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ (U.sp f).G)
    {r s : RTm I (S.etrg f :: Γ) k .reg} {Z : Assn I Γ} (z : RTm I Γ l (.lab k))
    (hv : I.ValEq v w)
    (hr : Der V T (.eqReg L.wk ((F.term r).ssubst z.wk) ((F.term s).ssubst z.wk)
      ((F.assn ((U.sp f).postAt v e)).star Z.wk))) :
    Der V T (.eqReg L ((F.term (.op f v r)).ssubst z) ((F.term (.op f w s)).ssubst z)
      ((F.assn ((U.sp f).preAt v e)).star Z)) := by
  change Der V T (.eqReg _ ((call _ _ _).ssubst z) ((call _ _ _).ssubst z) _)
  rw [call_subst, call_subst]
  exact congr_call H K e hv hr

theorem useAfter {L : LTyR I Γ l} {M : LTyR I Γ k} {P : Assn I Γ}
    {r s : RTm I Γ k .reg} {z : RTm I Γ k (.lab k)} {c : RTm I Γ l (.lab k)}
    {a b a' b' : T.E Γ} (hz : Der V T (.lab .part M z M)) (hc : Der V T (.lab .part L c M))
    (hzc : Der V T (.lab .part L (z.ssubst c) M)) (ignores : Der V T (.eqLab L c (z.ssubst c) M))
    (hr : Der V T (.reg .part M r P a)) (hs : Der V T (.reg .part M s P b))
    (hr' : Der V T (.reg .part M (r.ssubst z) P a')) (hs' : Der V T (.reg .part M (s.ssubst z) P b'))
    (eq : Der V T (.eqReg M (r.ssubst z) (s.ssubst z) P)) :
    Der V T (.eqReg L (.slet c r) (.slet c s) P) := by
  have through {t : RTm I Γ k .reg} {x y : T.E Γ}
      (ht : Der V T (.reg .part M t P x)) (ht' : Der V T (.reg .part M (t.ssubst z) P y)) :
      Der V T (.eqReg L (.slet c t) (.slet c (t.ssubst z)) P) := by
    have ht₁ := Der.sletReg hz ht
    have reassoc : Der V T (.eqReg L (.slet c (.slet z t)) (.slet (z.ssubst c) t) P) :=
      Der.stoupBetaReg (.sletReg hc ht₁) (.sletReg hzc ht)
    exact .transReg (.congSletReg ignores (.reflReg ht))
      (.transReg (.symmReg reassoc) (.congSletReg (.reflLab hc) (.stoupBetaReg ht₁ ht')))
  exact .transReg (through hr hr')
    (.transReg (.congSletReg (.reflLab hc) eq) (.symmReg (through hs hs')))

end SSA.Ref.RepresentationHavoc.Proofs
