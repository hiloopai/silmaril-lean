module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Complete
import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Valid

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open AssertionCompleteness.Pointers (unrestricted)

variable {r s : RTm I Γ l .reg} {P : Assn I Γ}

private theorem safe (hr : Pure r) : TypReg (unrestricted I Γ l) r P := by
  intro γ
  rcases leaves hr γ with h | ⟨y, h⟩
  · rw [h]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩
  · rw [h]
    refine Machine.Triple.ret (LTyR.supports_post _ γ) (fun w _ => ?_)
    change w ∈ (unrestricted I Γ l).at γ y
    simpa only [free, LTyR.at_set] using any γ y w

theorem valid_iff (hr : Pure r) (hs : Pure s) :
    EqReg (unrestricted I Γ l) r s P ↔ ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ := by
  constructor
  · intro h γ ⟨w, hw⟩
    exact Partial.Proofs.same I w (leaves hr γ) (leaves hs γ)
      (h.2.2 γ w hw SepAlg.emp w (SepAlg.join_emp w))
  · intro h
    exact eqReg_iff.mpr ⟨safe hr, safe hs, fun γ w hw _ _ _ => by rw [h γ ⟨w, hw⟩]⟩

/-- Reachable silence suffices, even if the original syntax contains
instructions of arbitrary arity in unreachable code. -/
theorem silent_complete (E : PureEffects e) {a b : Reg S Γ l}
    (h : EqReg (unrestricted I Γ l) (realize I a) (realize I b) P)
    (ha : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I a).den γ))
    (hb : ∀ γ, (P.sat γ).Nonempty → Leaf ((realize I b).den γ)) :
    Control sg e (unrestricted I Γ l) (realize I a) (realize I b) P := by
  apply (Partial.control_iff sg e h ha hb).mpr
  apply derive E (realize_pure _ (Partial.cut_pure a)) (realize_pure _ (Partial.cut_pure b))
  intro γ hp
  rw [Partial.cut_eq I (ha γ hp), Partial.cut_eq I (hb γ hp)]
  obtain ⟨w, hw⟩ := hp
  exact Partial.Proofs.same I w (ha γ ⟨w, hw⟩) (hb γ ⟨w, hw⟩)
    (h.2.2 γ w hw SepAlg.emp w (SepAlg.join_emp w))

/-- Pointwise region completeness also gives record completeness
by arrow and record eta, without any extensionality rule. -/
private theorem lab_derive (E : PureEffects e) {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (ht : Pure t) (hu : Pure u) (hm : One M)
    (h : ∀ γ x, (M.at γ x).Nonempty → t.den γ x = u.den γ x) : LabEq sg e t u M := by
  induction M with
  | top =>
    exact ⟨_, (ControlEq.topEta (d1 := lab E ht hm) (d2 := .top)).transLab
      (ControlEq.topEta (d1 := lab E hu hm) (d2 := .top)).symmLab⟩
  | arr A P φ =>
    let body (v : RTm I Γ l (.lab (.arr A))) := RTm.app v.wk (.var .z)
    have eta (v : RTm I Γ l (.lab (.arr A))) (hv : Pure v) :
        LabEq sg e (.lam (body v)) v (.arr A P φ) :=
      ⟨_, .arrEta (d1 := lab E (t := .lam (body v)) (pure_wk hv) hm) (d2 := lab E hv hm)⟩
    have eq : Control sg e (unrestricted I _ _) (body t) (body u) P := by
      apply derive E (r := body t) (s := body u) (pure_wk ht) (pure_wk hu)
      rintro ⟨γ, x⟩ hp
      simpa only [body, RTm.den, Model.val, Model.var, RTm.den_wk] using h γ x hp
    have q : Control sg e (free I Γ l).wk (body t) (body u) P := by
      rw [free_wk]
      exact ⟨_, eq.choose_spec.effEq (h2 := (LTyR.set_set ..).symm)⟩
    exact lab_chain (lab_rev (eta t ht)) (lab_chain ⟨_, q.choose_spec.congLam⟩ (eta u hu))
  | prod K J ia ib =>
    have a := ia (t := .fst t) (u := .fst u) ht hu hm.1 (fun γ x => h γ (.inl x))
    have b := ib (t := .snd t) (u := .snd u) ht hu hm.2 (fun γ x => h γ (.inr x))
    have eta (v : RTm I Γ l (.lab (.prod _ _))) (hv : Pure v) :
        LabEq sg e (.pair (.fst v) (.snd v)) v (.prod K J) :=
      ⟨_, .andEta (d1 := lab E (t := .pair (.fst v) (.snd v)) ⟨hv, hv⟩ hm) (d2 := lab E hv hm)⟩
    exact lab_chain (lab_rev (eta t ht)) (lab_chain ⟨_, a.choose_spec.congPair b.choose_spec⟩ (eta u hu))

theorem complete_lab (E : PureEffects e) {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (ht : Pure t) (hu : Pure u) (h : EqLab (unrestricted I Γ l) t u M) :
    ∃ d : Der sg e (.eqLab (unrestricted I Γ l) t u M), ControlEq d := by
  have q : LabEq sg e t u (M.set .one) := by
    apply lab_derive E ht hu (one_set M)
    rintro γ x ⟨w, hw⟩
    rw [LTyR.at_set] at hw
    exact Partial.Proofs.same I w (leaves ht γ x) (leaves hu γ x)
      (h.2.2 γ x w hw SepAlg.emp w (SepAlg.join_emp w))
  exact ⟨_, q.choose_spec.effEqLab (h2 := LTyR.set_set ..) (h3 := LTyR.set_set ..)⟩

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
