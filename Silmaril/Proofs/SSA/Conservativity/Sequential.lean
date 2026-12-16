module

public import Silmaril.SSA.Conservativity.Sequential

public section

namespace SSA.Conservativity.Sequential.Proofs

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem embed_ren {Δ : Ctx S} (u : LTm S Γ l p) (ρ : Ren Γ Δ) :
    embed I (u.ren ρ) = (embed I u).ren ρ := by
  induction u generalizing Δ <;> simp_all [embed, LTm.ren, RTm.ren]

theorem embed_subst {Δ : Ctx S} (u : LTm S Γ l p) (σ : Subst Γ Δ) :
    embed I (u.subst σ) = (embed I u).subst σ := by
  induction u generalizing Δ <;> simp_all [embed, LTm.subst, RTm.subst]

theorem embed_ssubst (u : LTm S Γ l p) (t : Lbl S Γ k l) :
    embed I (u.ssubst t) = (embed I u).ssubst (embed I t) := by
  induction u generalizing k <;> simp_all [embed, LTm.ssubst, RTm.ssubst, embed_ren]

theorem erase_embed (u : LTm S Γ l p) : erase (embed I u) = some u := by
  induction u <;> simp_all [embed, erase]

theorem coarse_grades (I : Model 𝔸 S W) : Grades (coarse I) where
  pure := rfl
  wkOne := rfl
  wkBound := rfl
  joinOne := ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩
  joinBound := Fx.le_none _
  oneBound := Fx.le_none _
  opBound _ _ := Fx.le_none _

theorem exits_wk (Γ : Ctx S) (φ : Fx) (l : S.LTy) (A : S.Ty) :
    (exits I Γ φ l).wk (A := A) = exits I (A :: Γ) φ l := by
  induction l with
  | arr _ | top => rfl
  | prod l k ih ik => exact congrArg₂ LTyR.prod ih ik

theorem exits_set (Γ : Ctx S) (φ ψ : Fx) (l : S.LTy) :
    (exits I Γ φ l).set ψ = exits I Γ ψ l := by
  induction l with
  | arr _ | top => rfl
  | prod l k ih ik => exact congrArg₂ LTyR.prod ih ik

theorem exits_sub (Γ : Ctx S) (l : S.LTy) :
    SubD (exits I Γ Fx.one l) (exits I Γ Fx.none l) := by
  induction l with
  | top => exact .top
  | arr _ => exact .arr (fun _ _ h => h) (Fx.one_le _)
  | prod l k ih ik => exact .prod ih ik

private def At (Sg : Specs I) (E : EffAlg I) (m : Mode) (φ : Fx) (ε : E.E Γ) :
    {p : S.CTy} → LTm S Γ l p → Prop
  | .reg, u => Der Sg E (.reg m (exits I Γ φ l) (embed I u) .top ε)
  | .lab k, u => Der Sg E (.lab m (exits I Γ φ l) (embed I u) (exits I Γ φ k))

theorem frame_pre {Q : Assn I Γ} (h : ∀ γ, emp ∈ Q.sat γ) :
    Assn.top.Entails (Q.star .top) :=
  fun γ w _ => ⟨emp, w, h γ, trivial, join_comm (join_emp w)⟩

private theorem types (fp : FreePre Sg) (g : Grades E) (u : LTm S Γ l p) :
    At Sg E .part Fx.none E.inhale u := by
  induction u with
  | stoup => exact .stoup
  | top => exact .top
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih ik => exact .pair ih ik
  | fix _ _ ih ik => exact .fix ih ik
  | @slet Γ l k p _ _ ih ik =>
    cases p with
    | reg => exact .sletReg ih ik
    | lab _ => exact .sletLab ih ik
  | lam _ ih =>
    unfold At at ih
    rw [← exits_wk] at ih
    exact .subLab (.lam ih) (.arr (fun _ _ h => h) (Fx.le_none _))
  | app _ v ih => exact .app ih v ⟨E.not_inhale .ro, E.not_inhale .det, E.not_inhale .nb⟩
  | abort v => exact .subEffectReg (.abort v) g.oneBound
  | let_ v r ih =>
    apply Der.let_
    rw [exits_wk, g.wkBound]
    exact .conseq ih fun _ _ _ => trivial
  | letpair v r ih =>
    apply Der.letpair
    rw [exits_wk, exits_wk, g.wkBound, g.wkBound]
    exact .conseq ih fun _ _ _ => trivial
  | case v r s ih ik =>
    refine .subEffectReg (.case ?_ ?_) g.joinBound
    · rw [exits_wk, g.wkBound]
      exact .conseq ih fun _ _ _ => trivial
    · rw [exits_wk, g.wkBound]
      exact .conseq ik fun _ _ _ => trivial
  | op f v r ih =>
    obtain ⟨e, he⟩ := fp f v
    refine .subEffectReg (.conseq (.op v e ?_) (frame_pre he)) (g.opBound f v)
    rw [exits_wk, g.wkBound]
    exact .conseq ih fun _ _ _ => trivial

private theorem pureTypes (g : Grades E) {u : LTm S Γ l p} (hp : u.Pure) :
    At Sg E .tot Fx.one E.one u := by
  induction hp with
  | stoup => exact .stoup
  | top => exact .top
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih ik => exact .pair ih ik
  | @slet Γ l k p _ _ _ _ ih ik =>
    cases p with
    | reg => exact .sletReg ih ik
    | lab _ => exact .sletLab ih ik
  | lam _ ih =>
    unfold At at ih
    rw [← exits_wk] at ih
    exact .subLab (.lam ih) (.arr (fun _ _ h => h) (by rw [g.pure]; exact Fx.le_refl _))
  | app v _ ih => exact .app ih v (Fx.one_le _)
  | abort v => exact .abort v
  | let_ v _ ih =>
    apply Der.let_
    rw [exits_wk, g.wkOne]
    exact .conseq ih fun _ _ _ => trivial
  | letpair v _ ih =>
    apply Der.letpair
    rw [exits_wk, exits_wk, g.wkOne, g.wkOne]
    exact .conseq ih fun _ _ _ => trivial
  | case v _ _ ih ik =>
    refine .subEffectReg (.case ?_ ?_) g.joinOne
    · rw [exits_wk, g.wkOne]
      exact .conseq ih fun _ _ _ => trivial
    · rw [exits_wk, g.wkOne]
      exact .conseq ik fun _ _ _ => trivial

theorem type_reg (fp : FreePre Sg) (g : Grades E) (r : Reg S Γ l) :
    Der Sg E (.reg .part (exits I Γ Fx.none l) (embed I r) .top E.inhale) :=
  types fp g r

theorem type_lab (fp : FreePre Sg) (g : Grades E) (t : Lbl S Γ l k) :
    Der Sg E (.lab .part (exits I Γ Fx.none l) (embed I t) (exits I Γ Fx.none k)) :=
  types fp g t

theorem pure_lab (g : Grades E) {t : Lbl S Γ l k} (h : t.Pure) :
    Der Sg E (.lab .tot (exits I Γ Fx.one l) (embed I t) (exits I Γ Fx.one k)) :=
  pureTypes g h

end SSA.Conservativity.Sequential.Proofs
