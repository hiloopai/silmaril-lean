module

public import Silmaril.SSA.ImplementationDerivations.Defs

/-! Transport the generators of Krishnaswami's concurrent rules. -/

public section

namespace SSA.Ref.ImplementationDerivations.Proofs

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  {F : Translation T B} {G : Effects B E D}
  {U : Specs I} {V : Specs B.model} {X : CAx T} {Y : CAx (B.threads T)}
  {L : LTyR T.parts Γ l} {P Z : CAssn T Γ} {b : Bool}

theorem instantiate (closed : CAx.SubstClosed Y) {f : S.EOp} (c : Body (B.threads T) f)
    (d : CDer V D Y (.reg .tot
      (.arr _ (liftA T ((U.sp f).postAt (Γ := [(U.sp f).G, S.esrc f]) (.var (.s .z)) (.var .z))) Fx.one)
      (c.subst (ImplementationMaps.argument (.var (.s .z))))
      (liftA T ((U.sp f).preAt (.var (.s .z)) (.var .z))) (G.send (E.act f (.var (.s .z))))))
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G) :
    CDer V D Y (.reg .tot (.arr _ (liftA T ((U.sp f).postAt v e)) Fx.one)
      (c.subst (ImplementationMaps.argument v)) (liftA T ((U.sp f).preAt v e)) (G.send (E.act f v))) := by
  let σ : Subst [(U.sp f).G, S.esrc f] Γ := (ImplementationMaps.argument v).cons e
  have hs := d.subst' closed σ
  simp only [CJudg.subst, LTyR.substS_arr, CTm.subst_subst, ImplementationMaps.argument_comp,
    ← G.subst, E.subst_act, liftA_substS, Spec.postAt_substS, Spec.preAt_substS] at hs
  simpa only [Tm.subst, σ, ImplementationMaps.argument, Subst.cons, Tm.up_pure] using hs

variable (H : Actions F G U V Y) {m : Mode} {f : S.EOp}
  (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G)
  {r r' : CTm (B.threads T) (S.etrg f :: Γ) l .reg}

include H

theorem typed_call {a : D.E Γ}
    (hr : CDer V D Y (.reg m L.wk r ((liftA T ((U.sp f).postAt v e)).star Z.wk) (D.wk a))) :
    CDer V D Y (.reg m L (call (F.body f) v r)
      ((liftA T ((U.sp f).preAt v e)).star Z) (D.seq (G.send (E.act f v)) a)) := by
  cases hb : F.body f with
  | none =>
    obtain ⟨e', hp, hq, ha⟩ := H.kept hb v e
    rw [hp, ha]
    rw [hq] at hr
    exact .op m v e' hr
  | some t =>
    have hm : CDer V D Y (.reg m (.arr _ (liftA T ((U.sp f).postAt v e)) Fx.one)
        (t.subst (ImplementationMaps.argument v)) (liftA T ((U.sp f).preAt v e)) (G.send (E.act f v))) := by
      cases m with
      | tot => exact H.typed hb v e
      | part => exact .forgetReg (H.typed hb v e)
    refine .sletReg m ?_ (.thenReg m (.frameReg m hm Z) a)
    exact .subLab m (.lam m hr) (.arr (fun _ _ h => h)
      ((D.fx_wk a).trans (Fx.both_le_right Fx.one (D.fx a))))

theorem congr_call
    (hr : CDer V D Y (.eqReg b L.wk r r' ((liftA T ((U.sp f).postAt v e)).star Z.wk))) :
    CDer V D Y (.eqReg b L (call (F.body f) v r) (call (F.body f) v r')
      ((liftA T ((U.sp f).preAt v e)).star Z)) := by
  cases hb : F.body f with
  | none =>
    obtain ⟨e', hp, hq, _⟩ := H.kept hb v e
    rw [hp]
    rw [hq] at hr
    exact .congOp v e' hr
  | some t =>
    exact .congSletReg (.congLam Fx.one hr) (.reflReg (.frameReg .part (.forgetReg (H.typed hb v e)) Z))

end SSA.Ref.ImplementationDerivations.Proofs
