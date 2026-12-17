module

public import Silmaril.SSA.LoopObservation.Projection.Defs
import Silmaril.Proofs.SSA.LoopObservation.Paths

/-! Synthesize the largest input for a pure projection, for any exit.
The proof needs only the part, never guarantees on the selected exit. -/

public section

namespace SSA.LoopRetraction.Proofs

open Designated Designated.Ref SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l k : S.LTy} {P : S.CTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T}

private abbrev D (Sg : Specified.Ref.OpSpecs T) (E : CEffAlg T) (Ax : CAx T) :=
  RunOrder.Ref.CDerOn Sg E Ax PureRules

private def Largest (Sg : Specified.Ref.OpSpecs T) (E : CEffAlg T) (Ax : CAx T)
    (μ : Mode) (L : LTyR T.parts Γ l) (ε : E.E Γ) :
    {P : S.CTy} → CTm T Γ ξ l P → Prop
  | .reg, r => ∃ Q, D Sg E Ax (.reg μ L r Q ε) ∧
      ∀ γ w, (∀ y, Jumps r γ () y → w ∈ L.at γ y) → w ∈ Q.sat γ
  | .lab _, t => ∃ M, D Sg E Ax (.lab μ L t M) ∧
      ∀ γ x w, (∀ y, Jumps t γ x y → w ∈ L.at γ y) → w ∈ M.at γ x

private theorem largest {t : CTm T Γ ξ l P} (p : t.Pure) (μ : Mode)
    (L : LTyR T.parts Γ l) (ε : E.E Γ) (he : E.fx ε = Fx.none) :
    Largest Sg E Ax μ L ε t := by
  induction p with
  | stoup => exact ⟨L, .stoup trivial μ, fun _ _ _ h => h _ rfl⟩
  | fst _ ih =>
    obtain ⟨J,d,h⟩ := ih L ε he
    cases J; rename_i M K
    exact ⟨M, .fst trivial μ d, fun γ x w => h γ (.inl x) w⟩
  | snd _ ih =>
    obtain ⟨J,d,h⟩ := ih L ε he
    cases J; rename_i M K
    exact ⟨K, .snd trivial μ d, fun γ x w => h γ (.inr x) w⟩
  | pair _ _ ht hu =>
    obtain ⟨M, d, h⟩ := ht L ε he
    obtain ⟨K, e, g⟩ := hu L ε he
    refine ⟨.prod M K, .pair trivial μ d e, ?_⟩
    intro γ x w
    cases x with
    | inl a => exact h γ a w
    | inr a => exact g γ a w
  | top => exact ⟨.top, .top trivial μ, fun _ x => nomatch x⟩
  | lam _ ih =>
    obtain ⟨Q, d, h⟩ := ih L.wk (E.wk ε) ((E.fx_wk_eq ε).trans he)
    refine ⟨_, .lam trivial μ d, fun γ x w hw => h (γ,x) w ?_⟩
    intro y hj
    rw [LTyR.at_wk]
    exact hw y hj
  | app v _ ih =>
    obtain ⟨J,d,h⟩ := ih L ε he
    cases J; rename_i φ Q
    refine ⟨_, .app trivial μ d v (he.symm ▸ Fx.le_none φ), ?_⟩
    intro γ w hw
    change w ∈ Q.sat (γ,T.parts.val v.lg γ)
    rw [T.val_eq]
    exact h γ _ w hw
  | let_ v _ ih =>
    obtain ⟨Q, d, h⟩ := ih L.wk (E.wk ε) ((E.fx_wk_eq ε).trans he)
    refine ⟨Q.subst v.lg, .let_ trivial μ (.conseq trivial μ d ?_), ?_⟩
    · rintro ⟨γ,x⟩ w ⟨hw,hx⟩
      change x = T.parts.val v.lg γ at hx
      subst x
      exact hw
    · intro γ w hw
      change w ∈ Q.sat (γ,T.parts.val v.lg γ)
      rw [T.val_eq]
      apply h
      intro y hj
      rw [LTyR.at_wk]
      exact hw y hj
  | letpair v _ ih =>
    obtain ⟨Q, d, h⟩ := ih L.wk.wk (E.wk (E.wk ε)) (by rw [E.fx_wk_eq, E.fx_wk_eq, he])
    refine ⟨(Q.and (.pairTop v.lg)).ex.ex, .letpair trivial μ (.conseq trivial μ d ?_), ?_⟩
    · rintro ⟨⟨γ,x⟩,z⟩ w ⟨⟨a,b,hw,ha⟩,hx⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (x,z) from ha.symm.trans hx)
      exact hw
    · intro γ w hw
      refine ⟨_, _, ?_, T.val_eq v.lg γ⟩
      apply h
      intro y hj
      rw [LTyR.at_wk, LTyR.at_wk]
      exact hw y hj
  | case v _ _ ht hu =>
    obtain ⟨Q, d, h⟩ := ht L.wk (E.wk ε) ((E.fx_wk_eq ε).trans he)
    obtain ⟨R, e, g⟩ := hu L.wk (E.wk ε) ((E.fx_wk_eq ε).trans he)
    let H := ((Q.and (.inlTop v.lg)).ex).or (R.and (.inrTop v.lg)).ex
    refine ⟨H, .subEffectReg trivial μ (.case trivial μ (.conseq trivial μ d ?_)
      (.conseq trivial μ e ?_)) (E.join_le (E.le_refl H ε) (E.le_refl H ε)), ?_⟩
    · rintro ⟨γ,x⟩ w ⟨(⟨a,hw,ha⟩ | ⟨a,_,ha⟩),hx⟩
      · obtain rfl := show a = x from Sum.inl.inj (ha.symm.trans hx)
        exact hw
      · cases ha.symm.trans hx
    · rintro ⟨γ,x⟩ w ⟨(⟨a,_,ha⟩ | ⟨a,hw,ha⟩),hx⟩
      · cases ha.symm.trans hx
      · obtain rfl := show a = x from Sum.inr.inj (ha.symm.trans hx)
        exact hw
    · intro γ w hw
      simp only [Jumps] at hw
      cases hv : I.val v.lg γ with
      | inl a =>
        rw [hv] at hw
        exact .inl ⟨a, h (γ,a) w (by intro y hy; rw [LTyR.at_wk]; exact hw y hy), (T.val_eq _ γ).trans hv⟩
      | inr a =>
        rw [hv] at hw
        exact .inr ⟨a, g (γ,a) w (by intro y hy; rw [LTyR.at_wk]; exact hw y hy), (T.val_eq _ γ).trans hv⟩
  | abort v => exact ⟨.top, .subEffectReg trivial μ (.abort trivial μ v) (E.one_le _ _),
      fun _ _ _ => trivial⟩
  | @slet _ _ _ _ P _ _ _ _ ht hu =>
    obtain ⟨K, d, h⟩ := ht L ε he
    cases P with
    | reg =>
      obtain ⟨Q, e, g⟩ := hu K ε he
      exact ⟨Q, .sletReg trivial μ d e, fun γ w hw =>
        g γ w fun z hz => h γ z w fun y hy => hw y ⟨z,hz,hy⟩⟩
    | lab _ =>
      obtain ⟨M, e, g⟩ := hu K ε he
      exact ⟨M, .sletLab trivial μ d e, fun γ x w hw =>
        g γ x w fun z hz => h γ z w fun y hy => hw y ⟨z,hz,hy⟩⟩

private theorem pureRen {t : CTm T Γ ξ l P} (p : t.Pure) (ρ : MRen ξ ζ) : (t.ren ρ).Pure := by
  induction p generalizing Δ <;> constructor <;> apply_rules only [*]

theorem subNone (L K : LTyR T.parts Γ l) (h : ∀ γ x, K.at γ x ⊆ L.at γ x) :
    SubD L (K.set Fx.none) := by
  induction K with
  | top => cases L; exact .top
  | arr => cases L; exact .arr (fun ⟨γ,x⟩ => h γ x) (Fx.le_none _)
  | prod _ _ hi hj =>
    cases L
    exact .prod (hi _ (fun γ x => h γ (.inl x))) (hj _ (fun γ x => h γ (.inr x)))

/-- The effect of joining a ghost thread id has no guarantees. This is
only a choice of grade; the program contains no join and does not change. -/
theorem joinFx (E : CEffAlg T) (Γ : Ctx S) :
    E.fx (E.joinT (Γ := .base T.tid :: Γ) (.var .z)) = Fx.none := by
  unfold CEffAlg.fx Fx.none
  simp only [E.not_joinT]

/-- Hide the unused id after retyping. No weakening theorem for the
original typing or assumption about the laws is needed. -/
theorem projection {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {μ ν : Mode}
    {t : CTm T Γ ξ l (.lab k)} (p : t.Pure) (d : Lockset.Ref.CDer Sg E Ax (.lab μ L t M)) :
    RunOrder.Ref.CDerOn Sg E Ax PureRules (.lab ν L t (M.set Fx.none)) := by
  let X := Ty.base T.tid
  have pp : (t.wkG (A := X)).Pure := pureRen p .wkG
  obtain ⟨K, dk, good⟩ := largest (Sg := Sg) (Ax := Ax) pp ν L.wk _ (joinFx E Γ)
  refine .subLab trivial ν (.exLab trivial ν dk) (subNone K.ex M ?_)
  intro γ x w hw
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  rw [LTyR.at_ex]
  refine ⟨T.tidN.of a, good _ _ _ ?_⟩
  intro y hj
  rw [LTyR.at_wk]
  exact preserves d γ x y ((wkG (V := X) t γ (T.tidN.of a) x y).mp hj) hw

end SSA.LoopRetraction.Proofs
