module

public import Silmaril.SSA.Conservativity.Defs

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

theorem plain_wk (T : ThrModel I) (Γ : Ctx S) (l : S.LTy) (A : S.Ty) :
    (plain T Γ l).wk (A := A) = plain T (A :: Γ) l := by
  induction l with
  | arr _ | top => rfl
  | prod l k ih ik => exact congrArg₂ LTyR.prod ih ik

theorem frame_pre {Q : Assn I Γ} (h : ∀ γ, emp ∈ Q.sat γ) (P : CAssn T Γ) :
    P.Entails ((liftA T Q).star P) :=
  fun γ w hw => ⟨emp, w, ⟨h γ, rfl, rfl⟩, hw, join_comm (join_emp w)⟩

-- Effects assembled from closed generators can be pulled out of every value binder.
private inductive Bound (S : Sig) where
  | inhale
  | one
  | op (f : S.EOp) (tail : Bound S)
  | join (a b : Bound S)

private def Bound.eval (𝓔 : CEffAlg T) (Γ : Ctx S) : Bound S → 𝓔.E Γ
  | .inhale => 𝓔.inhale
  | .one => 𝓔.one
  | .op f a => 𝓔.seq (𝓔.actAny f) (a.eval 𝓔 Γ)
  | .join a b => 𝓔.join (a.eval 𝓔 Γ) (b.eval 𝓔 Γ)

private theorem Bound.wk (a : Bound S) (A : S.Ty) :
    𝓔.wk (A := A) (a.eval 𝓔 Γ) = a.eval 𝓔 (A :: Γ) := by
  rw [𝓔.wk_eq]
  induction a with
  | inhale => exact 𝓔.subst_inhale _
  | one => exact 𝓔.subst_one _
  | op f a ih => simp only [eval, 𝓔.subst_seq, 𝓔.subst_actAny, ih]
  | join a b ih ik => simp only [eval, 𝓔.subst_join, ih, ik]

private def Bounded (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    {p : S.CTy} → LTm S Γ l p → Prop
  | .reg, r => ∃ a : Bound S, CDer Sg 𝓔 Ax (.reg .part (plain T Γ l) (r.emb T) .top (a.eval 𝓔 Γ))
  | .lab k, t => CDer Sg 𝓔 Ax (.lab .part (plain T Γ l) (t.emb T) (plain T Γ k))

private theorem bounded (h : FreePre Sg) (u : LTm S Γ l p) : Bounded Sg 𝓔 Ax u := by
  induction u with
  | stoup => exact .stoup _
  | top => exact .top _
  | fst t ih => exact .fst _ ih
  | snd t ih => exact .snd _ ih
  | pair t s ih ik => exact .pair _ ih ik
  | fix s t ih ik => exact .fix ih ik
  | lam r ih =>
    obtain ⟨a, hr⟩ := ih
    rw [← plain_wk] at hr
    exact .subLab _ (.lam _ hr) (.arr (fun _ _ hx => hx) (Fx.le_none _))
  | app t v ih =>
    exact ⟨.inhale, .app _ ih v ⟨𝓔.not_inhale .ro, 𝓔.not_inhale .det, 𝓔.not_inhale .nb⟩⟩
  | abort v => exact ⟨.one, .abort _ v⟩
  | let_ v r ih =>
    obtain ⟨a, hr⟩ := ih
    refine ⟨a, .let_ _ ?_⟩
    rw [plain_wk, Bound.wk]
    exact .conseq _ hr fun _ _ _ => trivial
  | letpair v r ih =>
    obtain ⟨a, hr⟩ := ih
    refine ⟨a, .letpair _ ?_⟩
    rw [plain_wk, plain_wk, Bound.wk, Bound.wk]
    exact .conseq _ hr fun _ _ _ => trivial
  | case v r s ih ik =>
    obtain ⟨a, hr⟩ := ih
    obtain ⟨d, hs⟩ := ik
    refine ⟨.join a d, .case _ ?_ ?_⟩
    · rw [plain_wk, Bound.wk]
      exact .conseq _ hr fun _ _ _ => trivial
    · rw [plain_wk, Bound.wk]
      exact .conseq _ hs fun _ _ _ => trivial
  | op f v r ih =>
    obtain ⟨a, hr⟩ := ih
    obtain ⟨e, he⟩ := h f v
    refine ⟨.op f a, .subEffectReg _ (.conseq _ (.op _ v e ?_) (frame_pre he .top))
      (𝓔.seq_mono (𝓔.act_le_any .top f v) (𝓔.le_refl _ _))⟩
    rw [plain_wk, Bound.wk]
    exact .conseq _ hr fun _ _ _ => trivial
  | @slet Γ l k p t u ih ik =>
    cases p with
    | lab m => exact .sletLab _ ih ik
    | reg =>
      obtain ⟨a, hr⟩ := ik
      exact ⟨a, .sletReg _ ih hr⟩

theorem type_reg (h : FreePre Sg) (u : Reg S Γ l) (P : CAssn T Γ) :
    ∃ ε, CDer Sg 𝓔 Ax (.reg .part (plain T Γ l) (u.emb T) P ε) := by
  obtain ⟨a, hr⟩ := bounded (𝓔 := 𝓔) (Ax := Ax) h u
  exact ⟨_, .conseq _ hr fun _ _ _ => trivial⟩

theorem type_lab (h : FreePre Sg) (u : Lbl S Γ l k) :
    CDer Sg 𝓔 Ax (.lab .part (plain T Γ l) (u.emb T) (plain T Γ k)) :=
  bounded h u

end SSA.Conservativity.Proofs
