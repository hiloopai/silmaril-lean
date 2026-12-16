module

public import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Region

/-! Extend the uniform functionality test of `BasePreservation.Expansion.Value`
to jumps, pairs and both alternatives of a sum. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

open Expansion.Value (bit probe test functional_iff)
open SSA.BasePreservation.RootBeta.Test
variable {H : EffAlg (model N)} {Δ : Ctx sig} {X : sig.CTy}

private def Checks : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} → RTm (model N) Γ l X → Prop
  | _, _, _, .observe _ Q _ => ∀ δ, (Q.fam δ).Functional
  | _, _, _, .let_ _ r | _, _, _, .letpair _ r | _, _, _, .lam r => Checks r
  | _, _, _, .app t _ => Checks t
  | _, _, _, .case _ r s => Checks r ∨ Checks s
  | _, _, _, _ => True

private theorem surj_lift {ρ : Ren Γ Δ} (h : Function.Surjective ((model N).renEnv ρ)) :
    Function.Surjective ((model N).renEnv (ρ.lift (A := A))) := by
  rintro ⟨γ, a⟩
  obtain ⟨δ, rfl⟩ := h γ
  exact ⟨(δ, a), (model N).renEnv_lift ρ δ a⟩

private theorem unrename (r : RTm (model N) Γ l X) (ρ : Ren Γ Δ)
    (h : Function.Surjective ((model N).renEnv ρ)) (hc : Checks (r.ren ρ)) : Checks r := by
  induction r generalizing Δ <;> try exact trivial
  case let_ ih | lam ih => exact ih _ (surj_lift h) hc
  case letpair ih => exact ih _ (surj_lift (surj_lift h)) hc
  case app ih => exact ih _ h hc
  case case ih ik => exact hc.imp (ih _ (surj_lift h)) (ik _ (surj_lift h))
  case observe =>
    intro γ
    obtain ⟨δ, rfl⟩ := h γ
    rw [← RTm.fam_ren]
    exact hc δ

private theorem unweaken {r : RTm (model N) Γ l X} (a : (model N).ty A)
    (h : Checks (r.wk (A := A))) : Checks r :=
  unrename _ Ren.wk (fun δ => ⟨(δ, a), (model N).renEnv_wk δ a⟩) h

private def Necessary : Judg (model N) H → Prop
  | .reg _ _ t P _ => ∀ γ w, w ∈ P.sat γ → Checks t
  | .lab _ _ t M => ∀ γ x w, w ∈ M.at γ x → Checks t
  | _ => True

private theorem necessary {j : Judg (model N) H} (d : Der S H j) : Necessary j := by
  induction d <;> try exact trivial
  all_goals try assumption
  case subLab h ih => exact fun γ x w hw => ih γ x w (h.sound.1 γ x hw)
  case meet h k =>
    intro γ x w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ x w) (k γ x w)
  case frameLab ih =>
    intro γ x w hw
    rw [LTyR.at_star] at hw
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ x p hp
  case thenLab ih => simpa only [Necessary, LTyR.at_seq] using ih
  case exLab ih =>
    intro γ x w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨a, ha⟩ := hw
    exact unweaken a (ih (γ, a) x w ha)
  case eqEffectLab _ he _ _ ih _ _ => simpa only [Necessary, LTyR.at_eq_of_set_eq he] using ih
  case lam ih => exact fun γ x w hw => ih (γ, x) w hw
  all_goals first | exact fun _ _ _ _ => trivial | intro γ w hw
  all_goals try exact trivial
  all_goals try assumption
  case bot => exact hw.elim
  case conseq he ih => exact ih γ w (he γ hw)
  case or a b => exact hw.elim (a γ w) (b γ w)
  case frameReg ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ p hp
  case roInv ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ p hp.1
  case exReg ih =>
    obtain ⟨a, ha⟩ := hw
    exact unweaken a (ih (γ, a) w ha)
  case app v _ ih => exact ih γ ((model N).val v γ) w hw
  case let_ v _ _ _ ih => exact ih (γ, (model N).val v γ) w ⟨hw, rfl⟩
  case letpair v _ _ _ ih => exact ih ((γ, ((model N).val v γ).1), ((model N).val v γ).2) w ⟨hw, rfl⟩
  case case v _ _ _ _ _ _ ih ik =>
    cases e : (model N).val v γ with
    | inl a => exact .inl (ih (γ, a) w ⟨hw, e⟩)
    | inr b => exact .inr (ik (γ, b) w ⟨hw, e⟩)

private theorem rejects (γ : (model N).env Γ) : ¬ Checks (probe N (.var (.z : Var (bit :: Γ) bit))) := by
  intro h
  exact (functional_iff _ _).mp (h (γ, Sum.inr ())) (by simp only [Model.val, Model.var])

theorem no_typing (i : Form) (m : Mode) (L : LTyR (model N) [] (.arr .unit)) (P : Assn (model N) [])
    (hp : ∃ γ w, w ∈ P.sat γ) (ε : H.E []) : ¬ Der S H (.reg m L (redex N i) P ε) := by
  obtain ⟨γ, w, hw⟩ := hp
  intro h
  have g := necessary h γ w hw
  cases i with
  | let_ | arrow => exact rejects γ g
  | pair => exact rejects (Γ := [.unit]) (γ, ()) g
  | inl | inr => exact g.elim (rejects γ) (rejects γ)

private theorem reindex (v : Tm sig .pure Γ bit) (σ : Subst Γ Δ) :
    (probe N v).subst σ = probe N (v.subst σ) := by
  have e : (test N v).substS σ.lift = test N (v.subst σ) := by
    apply Assn.ext
    rintro ⟨δ, b⟩
    show (test N v).sat ((model N).substEnv σ.lift (δ, b)) = _
    rw [Model.substEnv_lift]
    simp only [test, Assn.or, Assn.wk, Assn.eqTop, Assn.eq, Assn.pure, Assn.map, Model.val_subst, Model.val]
  simp only [probe, RTm.subst, e, Tm.subst]

private theorem one_bit :
    (probe N (.var (.z : Var [bit] bit))).subst₁ (.inl .unit) = reduced N := by
  simp only [RTm.subst₁, reindex, Tm.subst, Subst.cons, Tm.up_pure, reduced]

private theorem second_bit :
    (probe N (.var (.z : Var [bit, .unit] bit))).subst₂ .unit (.inl .unit) = reduced N := by
  simp only [RTm.subst₂, reindex, Tm.subst, Subst.cons, Tm.up_pure, reduced]

theorem step (i : Form) : ValueStep (redex N i) (reduced N) := by
  cases i with
  | let_ => rw [← one_bit]; exact .value (.let_ _ _) trivial
  | pair => rw [← second_bit]; exact .value (.prod _ _ _) trivial
  | inl => rw [← one_bit]; exact .value (.inl _ _ _) trivial
  | inr => rw [← one_bit]; exact .value (.inr _ _ _) trivial
  | arrow => rw [← one_bit]; exact .arrow _ _

theorem total : D (specs N) (.reg .tot (.arr .unit .top .one) (reduced N) .emp Fx.one) := by
  have h := (contract (.value (.let_ .unit (probe N (.inl .unit) (Γ := [.unit]))) trivial)
    (toDer (Expansion.Value.reduced_total N))).1
  simpa only [RTm.subst₁, reindex, Tm.subst, reduced] using h

end SSA.BasePreservation.RootBeta.Proofs
