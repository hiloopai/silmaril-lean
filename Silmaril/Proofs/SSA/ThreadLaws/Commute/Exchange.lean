module

public import Silmaril.Proofs.SSA.ThreadLaws.Commute.Typing
public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms

/-! Deriving the intermediate typings and outer equation of Neel Krishnaswami,
*SSA v2*, `notes/concurrent/equations.md` §4.12 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. -/

public section

namespace SSA.Ref.ThreadLaws.Commute

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {P Q : FmlIn T Γ} {D : CAssn T Γ} {U : CAssn T (A :: Γ)}
  {c : CTm T Γ (.arr .unit) .reg} {d : CTm T Γ (.arr A) .reg}
  {r : CTm T (A :: Γ) l .reg} {εc εd : 𝓔.E Γ} {εr : 𝓔.E (A :: Γ)} {φ ψ : Fx}

open Silmaril.SSA.ThreadLaws.Commute

private theorem ren_lift_swap :
    (Ren.wk (Γ := Γ) (A := B)).lift.comp (Ren.swap (B := A)) = Ren.wk := by
  funext C x
  cases x <;> rfl

theorem join_swap (r : CTm T (A :: Γ) l .reg) :
    (CTm.join (.var (.s .z)) (r.ren Ren.wk.lift)).ren Ren.swap =
      .join (.var .z) r.wk := by
  change CTm.join (.var .z) ((r.ren Ren.wk.lift).ren Ren.swap) = _
  rw [CTm.ren_ren, ren_lift_swap]

theorem lift_stoup (L : LTyR T.parts Γ l) :
    (L.wk (A := A)).ren (Ren.wk (A := B)).lift = (L.wk (A := B)).wk := by
  simp only [LTyR.wk_eq_ren, LTyR.ren_ren]
  rfl

noncomputable abbrev across (U : CAssn T (A :: Γ)) : CAssn T (A :: .base T.tid :: Γ) :=
  U.map (fun γ => (γ.1.1, γ.2)) (fun _ _ => rfl)

theorem across_star (Q : FmlIn T Γ) (U : CAssn T (A :: Γ)) :
    (Q.wk.assn.star U).ren Ren.wk.lift = Q.wk.wk.assn.star (across U) := by
  apply Assn.ext
  rintro ⟨⟨γ, a⟩, x⟩
  simp only [Assn.ren, Assn.map]
  erw [Model.renEnv_lift, Model.renEnv_wk]
  rfl

private theorem insert_tid (hlaw : CLaw.SubstClosed 𝓔 Ax)
    (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr)) :
    CDer Sg 𝓔 Ax (.reg .part (L.wk (A := .base T.tid)).wk (r.ren Ren.wk.lift)
      (Q.wk.wk.assn.star (across U)) (𝓔.ren Ren.wk.lift εr)) := by
  let ρ : Ren (A :: Γ) (A :: .base T.tid :: Γ) := Ren.wk.lift
  have h := hr.ren hlaw ρ
  change CDer Sg 𝓔 Ax (.reg .part (L.wk.ren ρ) (r.ren ρ)
    ((Q.wk.assn.star U).ren ρ) (𝓔.ren ρ εr)) at h
  rw [show (Q.wk.assn.star U).ren ρ = _ from across_star Q U,
    show L.wk.ren ρ = _ from lift_stoup L] at h
  exact h

theorem early_typed (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q.wk.assn φ) c P.assn εc))
    (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd))
    (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr)) :
    CDer Sg 𝓔 Ax (.reg .part L (early P Q c d r) (P.assn.star D)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq εd 𝓔.inhale)))) := by
  refine CDer.forkBoth .part hP (fun h => nomatch h) (child hc) ?_
  have he : 𝓔.wk (A := .base T.tid) (𝓔.seq εd 𝓔.inhale) = 𝓔.seq (𝓔.wk εd) 𝓔.inhale := by
    rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_inhale, ← 𝓔.wk_eq]
  rw [he]
  have hj := CDer.join (v := .var (.s .z)) (Q := Q.wk.wk) (insert_tid hlaw hr)
  have hw := hd.wk_reg hlaw (.base T.tid)
  have hd' := frame_left hw (handle (.var .z) Q.wk)
  rw [← Std.handle_wk (A := A) .z Q.wk] at hj
  exact seq_reg hd' hj

section Partial

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
  (hc : CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q.wk.assn φ) c P.assn εc))
  (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd))
  (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr))

include hlaw hc hr in
private theorem inner_serial :
    CDer Sg 𝓔 Ax (.reg .part L.wk (.slet (.lam r.wk) c.wk) (P.wk.assn.star U)
      (𝓔.seq (𝓔.wk εc) 𝓔.inhale)) :=
  unit_seq (P := P.wk) (Q := Q.wk) hlaw (hc.wk_reg hlaw A) hr

include hlaw hP hc hr in
private theorem inner_parallel :
    CDer Sg 𝓔 Ax (.reg .part L.wk (.fork P.wk Q.wk c.wk (.join (.var .z) r.wk))
      (P.wk.assn.star U) (𝓔.seq 𝓔.fork (𝓔.par (𝓔.wk εc) (𝓔.seq 𝓔.joinAny εr)))) :=
  immediate (P := P.wk) (Q := Q.wk) hlaw (fun γ => hP γ.1) (hc.wk_reg hlaw A) hr

include hlaw hP hc hd hr in
theorem typings_partial :
    CDer Sg 𝓔 Ax (.reg .part L (left c d r) (P.assn.star D) (𝓔.seq εc 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (early P Q c d r) (P.assn.star D)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq εd 𝓔.inhale)))) ∧
    CDer Sg 𝓔 Ax (.reg .part L (late P Q c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) ∧
    CDer Sg 𝓔 Ax (.reg .part L (right c d r) (P.assn.star D) (𝓔.seq εd 𝓔.inhale)) := by
  have pref := frame_left hd P.assn
  exact ⟨unit_seq hlaw hc (seq_reg (frame_left hd Q.assn) hr),
    early_typed hlaw hP hc hd hr, seq_reg pref (inner_parallel hlaw hP hc hr),
    seq_reg pref (inner_serial hlaw hc hr)⟩

end Partial

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
  (hc : CDer Sg 𝓔 Ax (.reg .tot (.arr .unit Q.wk.assn φ) c P.assn εc))
  (hd : CDer Sg 𝓔 Ax (.reg .tot (.arr A U ψ) d D εd))
  (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r (Q.wk.assn.star U) εr))

include hlaw hP hc hd hr in
theorem derive (hlc : c.Local) (hld : d.Local) :
    CDer Sg 𝓔 Ax (.eqReg true L (left c d r) (right c d r) (P.assn.star D)) := by
  obtain ⟨hleft, hearly, hlate, _⟩ := typings_partial hlaw hP (.forgetReg hc) (.forgetReg hd) hr
  have hfirst : CDer Sg 𝓔 Ax (.eqReg true L (early P Q c d r) (left c d r) (P.assn.star D)) :=
    .law (.forkFirst P Q d r hlc (child hc)) (fun _ h => h) hearly hleft
  have hpast : CDer Sg 𝓔 Ax (.eqReg true L (early P Q c d r) (late P Q c d r) (P.assn.star D)) := by
    have rule := CLaw.forkPast (Ax := Ax) (L := L) (Ty := CDer Sg 𝓔 Ax) P Q c
      (.join (.var (.s .z)) (r.ren Ren.wk.lift)) hld hd
    rw [join_swap] at rule
    exact .law rule (fun _ h => h) hearly hlate
  have hjoin : CDer Sg 𝓔 Ax (.eqReg true L.wk
      (.fork P.wk Q.wk c.wk (.join (.var .z) r.wk)) (.slet (.lam r.wk) c.wk)
      (P.wk.assn.star U)) :=
    .law (.forkJoin P.wk Q.wk c.wk r) (fun _ h => h)
      (inner_parallel hlaw hP (.forgetReg hc) hr) (inner_serial hlaw (.forgetReg hc) hr)
  refine .transReg (.symmReg hfirst) (.transReg hpast ?_)
  exact .congSletReg (.congLam ψ hjoin) (.reflReg (frame_left (.forgetReg hd) P.assn))

end SSA.Ref.ThreadLaws.Commute
