module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Compose
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Iteration

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

/-- A constant continuation can absorb a chain of silent returns.
It can also absorb silent divergence when it is the silent back edge. -/
@[expose] def Can {X : Type} (z : RTm I Γ l .reg) (t : I.T X) : Prop :=
  z = spin ∨ ∃ x, t = Tree.ret x

variable {X Y : Type} {z : RTm I Γ l .reg} {c : I.T X} {f : X → I.T Y}

theorem Can.wk (h : Can z c) : Can (z.wk (A := A)) c := by
  rcases h with rfl | h
  · exact .inl rfl
  · exact .inr h

theorem Can.first (h : Can z (c.bind f)) : Can z c := by
  rcases h with e | ⟨y, he⟩
  · exact .inl e
  · obtain ⟨x, hx, _⟩ := (AssertionFlowcharts.Proofs.bind_returns ..).mp he
    exact .inr ⟨x, hx⟩

theorem Can.next (h : Can z (c.bind f)) {x : X} (hx : c = Tree.ret x) : Can z (f x) := by
  rwa [hx, Tree.ret_bind] at h

theorem can_record (z : RTm I Γ l .reg) (u : RTm I Γ k (.lab j)) :
    ∃ M : LTyR I Γ j, One M ∧ ∀ γ x w, w ∈ M.at γ x ↔ Can z (u.den γ x) := by
  apply record (fun γ x _ => Can z (u.den γ x))
  rintro π γ x w (h | ⟨y, h⟩)
  · exact .inl h
  · exact .inr ⟨π • y, (RTm.den_smul π u γ x).symm.trans ((congrArg (π • ·) h).trans (Tree.smul_ret ..))⟩

@[expose] def Absorb (sg : Specs I) (e : EffAlg I) : {a : S.CTy} → RTm I Γ k a → Prop
  | .reg, r => ∀ {l} (z : RTm I Γ l .reg) (P : Assn I Γ), Pure z →
      (∀ γ w, w ∈ P.sat γ → Can z (r.den γ)) →
      RegEq sg e (r.ssubst (const z k)) z P
  | .lab j, u => ∀ {l} (z : RTm I Γ l .reg) (M : LTyR I Γ j), Pure z → One M →
      (∀ γ x w, w ∈ M.at γ x → Can z (u.den γ x)) →
      LabEq sg e (u.ssubst (const z k)) (const z j) M

variable (E : PureEffects e)
include E

/-- Use the intermediate contract to rewrite the continuation first.
No general weakening rule for derivations is needed. -/
theorem absorb_slet {u : RTm I Γ k (.lab j)} {t : RTm I Γ j p}
    (ht : Pure t) (hu : Absorb sg e u) (ha : Absorb sg e t) : Absorb sg e (.slet u t) := by
  cases p with
  | reg =>
    intro l z P hz hp
    obtain ⟨M, hm, can⟩ := can_record z u
    have d : Der sg e (.reg .part M t P e.one) :=
      typed_reg E ht hm (fun γ w hw y hy => (can ..).mpr ((hp γ w hw).next hy))
    have q := hu z M hz hm (fun γ x w hw => (can ..).mp hw)
    have sub : RegEq sg e (.slet (u.ssubst (const z k)) t) (.slet (const z j) t) P :=
      ⟨_, q.choose_spec.congSletReg (.reflReg (d1 := d))⟩
    exact PureLoop.Proofs.chain sub (PureLoop.Proofs.chain (beta_reg E (pure_const hz _) ht)
      (ha z P hz (fun γ w hw => (hp γ w hw).first)))
  | lab a =>
    intro l z P hz hP hp
    obtain ⟨M, hm, can⟩ := can_record z u
    have d : Der sg e (.lab .part M t P) :=
      typed_lab E ht hm hP (fun γ x w hw y hy => (can ..).mpr ((hp γ x w hw).next hy))
    have q := hu z M hz hm (fun γ x w hw => (can ..).mp hw)
    have sub : LabEq sg e (.slet (u.ssubst (const z k)) t) (.slet (const z j) t) P :=
      ⟨_, q.choose_spec.congSletLab (.reflLab (d1 := d))⟩
    exact lab_chain sub (lab_chain (beta_lab E (pure_const hz _) ht hP)
      (ha z P hz hP (fun γ x w hw => (hp γ x w hw).first)))

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
