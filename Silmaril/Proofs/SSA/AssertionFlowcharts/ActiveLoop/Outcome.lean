module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Cycle

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig} {P : Assn I Γ}

private theorem outset (γ : I.env Γ) {w} {R : W → Prop} (inv : Stable I R) (hw : R w) :
    I.M.out ((realize I active).den γ) w = I.M.out (⊥ : I.T PUnit) w := by
  have h := unfolds γ
  refine Machine.out_eq_iff'.mpr ⟨iff_of_false (safe h inv hw) I.M.not_faults_bot, fun _ =>
    ⟨fun o => ?_, iff_of_true (diverges h inv hw ((realize I active).supports_den γ)) I.M.diverges_bot⟩⟩
  exact iff_of_false (fun ⟨_, _, _, e, _⟩ => no_exit h e)
    (fun ⟨_, _, _, e, _⟩ => I.M.not_exits_bot e)

theorem plain (hp : P.Entails (ready I Γ)) (L : LTyR I Γ Exit) :
    EqReg L (realize I active) (realize I silent) P := by
  have live γ h (hh : h ∈ P.sat γ) g w (hj : Join h g w) : ∃ R, Stable I R ∧ R w :=
    hp γ hh 1 g w (by rwa [one_smul])
  apply eqReg_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro γ h hh g w hj
    obtain ⟨R, inv, hw⟩ := live γ h hh g w hj
    exact ⟨safe (unfolds γ) inv hw, fun _ _ _ e => (no_exit (unfolds γ) e).elim⟩
  · intro γ
    rw [show (realize I silent).den γ = ⊥ from spin_den γ]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ e => (I.M.not_exits_bot e).elim⟩
  · intro γ h hh g w hj
    obtain ⟨R, inv, hw⟩ := live γ h hh g w hj
    rw [show (realize I silent).den γ = ⊥ from spin_den γ]
    exact outset γ inv hw

private theorem by_right
    (hp : (P.wk.and (.inrTop (.pop () .unit))).Entails (ready I (.unit :: Γ))) :
    EqReg (.arr .unit .top .none) (realize I (tested active)) (realize I (tested silent)) P := by
  let t : Tm sig .pure Γ (.sum .unit .unit) := .pop () .unit
  have a := plain (I := I) (P := P.wk.and (.inrTop t))
    hp (.arr .unit .top .none)
  have b : EqReg (I := I) (.arr .unit .top .none) (.app .stoup .unit) (.app .stoup .unit)
      (P.wk.and (.inlTop t)) :=
    jumps_iff.mpr ⟨fun _ _ _ => trivial, fun _ _ => rfl⟩
  exact ⟨(b.1.case a.1).none, (b.2.1.case a.2.1).none, AgreeReg.case (fun _ => rfl) b.2.2 a.2.2⟩

theorem tested_eq (hp : P.Entails (ready I Γ)) :
    EqReg (.arr .unit .top .none) (realize I (tested active)) (realize I (tested silent)) P :=
  by_right (fun δ _ h => hp δ.1 h.1)

/-- A fault or an empty outcome set on entry cannot simulate bottom. -/
private theorem necessary {γ : I.env Γ} {w : W}
    (eq : I.M.out ((realize I active).den γ) w = I.M.out (⊥ : I.T PUnit) w) :
    Enabled I w := by
  obtain ⟨h, k⟩ := Machine.out_eq_iff'.mp eq
  have dv := (k (mt h.mp I.M.not_faults_bot)).2.mpr I.M.diverges_bot
  rcases dv.unfold with he | ⟨B, c, u, step, _⟩
  · exact (Tree.bot_ne_node _ _ (he.symm.trans (unfolds γ))).elim
  · obtain ⟨_, O, ho, hm⟩ := edge (unfolds γ) step
    exact ⟨O, ho, _, hm⟩

theorem tested_iff :
    EqReg (I := I) (Γ := []) (.arr .unit .top .none)
      (realize I (tested active)) (realize I (tested silent)) .top ↔
    I.pop () .unit = .inl .unit ∨ ∀ w, Enabled I w := by
  constructor
  · intro h
    cases he : I.pop () .unit with
    | inl x => exact .inl rfl
    | inr x =>
      right
      intro w
      have hh := (eqReg_iff.mp h).2.2 .unit w trivial emp w (join_emp w)
      simp only [tested, realize, RTm.den, Model.val, he] at hh
      rw [show (realize I (silent (Γ := [.unit]))).den (.unit, x) = ⊥ from spin_den (Γ := [.unit]) (.unit, x)] at hh
      exact necessary hh
  · rintro (he | h)
    · let t : Tm sig .pure [] (.sum .unit .unit) := .pop () .unit
      have hp : (Assn.top.wk.and (.inrTop t)).Entails (ready I [.unit]) := by
        rintro γ _ ⟨_, hy⟩
        have ee : I.val t γ.1 = Sum.inr γ.2 := hy
        simp only [t, Model.val, he] at ee
        cases ee
      exact by_right hp
    · exact tested_eq (ready_all h)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
