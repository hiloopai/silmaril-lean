module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Sys

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sys.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S}

theorem Div.unfold {s : St} (h : S.Div s) : S.bot s ∨ ∃ s', S.step s s' ∧ S.Div s' :=
  Div.proof_unfold h

theorem Div.of_bot {s : St} (h : S.bot s) : S.Div s :=
  ⟨fun x => x = s, rfl, fun _ e => Or.inl (e ▸ h)⟩

theorem Div.of_step {s s' : St} (hs : S.step s s') (h : S.Div s') : S.Div s :=
  Div.proof_of_step hs h

theorem Div.of_sreach {s s' : St} (hr : S.SReach s s') (h : S.Div s') : S.Div s := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head hs _ ih => exact Div.of_step hs ih

theorem Inf.unfold {s : St} (h : S.Inf s) :
    ∃ s₁ s₂, S.Reach s s₁ ∧ S.move s₁ true s₂ ∧ S.Inf s₂ :=
  Inf.proof_unfold h

theorem Inf.of_reach {s s' : St} (hr : S.Reach s s') (h : S.Inf s') : S.Inf s :=
  Inf.proof_of_reach hr h

theorem Inf.of_move {s s' : St} (hm : S.move s true s') (h : S.Inf s') : S.Inf s :=
  Inf.proof_of_move hm h

/-! ## From one system to another -/

section Two

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

/-- Finite runs: each step and each move of `U` is a finite run of `V`. -/
theorem reach_of (htr : ∀ u v u', R u v → U.tr u u' → ∃ v', V.Reach v v' ∧ R u' v') {u u' : St}
    {v : St'} (hR : R u v) (h : U.Reach u u') : ∃ v', V.Reach v v' ∧ R u' v' :=
  proof_reach_of htr hR h

/-- Divergence: each step of `U` is a step of `V`, and a state at `⊥` is one. -/
theorem div_of (hstep : ∀ u v u', R u v → U.step u u' → ∃ v', V.step v v' ∧ R u' v')
    (hbot : ∀ u v, R u v → U.bot u → V.bot v) {u : St} {v : St'} (hR : R u v) (h : U.Div u) :
    V.Div v :=
  proof_div_of hstep hbot hR h

/-- Infinite runs: a finite run of `U` is one of `V`, and a marked move of `U` is a finite run of
`V` and then a marked move. -/
theorem inf_of (hreach : ∀ u v u', R u v → U.Reach u u' → ∃ v', V.Reach v v' ∧ R u' v')
    (hmove : ∀ u v u', R u v → U.move u true u' →
      ∃ v₁ v', V.Reach v v₁ ∧ V.move v₁ true v' ∧ R u' v')
    {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  proof_inf_of hreach hmove hR h

/-- Infinite runs: as `inf_of`, and a marked move of `U` may be a finite run of `V`, a marked
move and a finite run again. -/
theorem inf_of_weak (hreach : ∀ u v u', R u v → U.Reach u u' → ∃ v', V.Reach v v' ∧ R u' v')
    (hmove : ∀ u v u', R u v → U.move u true u' →
      ∃ v₁ v₂ v', V.Reach v v₁ ∧ V.move v₁ true v₂ ∧ V.Reach v₂ v' ∧ R u' v')
    {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  proof_inf_of_weak hreach hmove hR h

end Two

namespace Sim

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem reach (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.Reach u u') :
    ∃ v', V.Reach v v' ∧ R u' v' :=
  proof_reach hS hR h

theorem div (hS : Sim U V R) {u : St} {v : St'} (hR : R u v) (h : U.Div u) : V.Div v :=
  div_of hS.step hS.bot hR h

theorem inf (hS : Sim U V R) {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  proof_inf hS hR h

/-- A system whose steps, moves and states at `⊥` are those of another, on the same states. -/
theorem of_le {U V : Sys St} (hstep : ∀ s s', U.step s s' → V.step s s')
    (hmove : ∀ s b s', U.move s b s' → ∃ b', V.move s b' s' ∧ (b = true → b' = true))
    (hbot : ∀ s, U.bot s → V.bot s) : Sim U V Eq :=
  proof_of_le hstep hmove hbot

end Sim

end Sys

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W} {F : St → Prop}

theorem apart_tr_iff {s s' : St} : (W.apart F).tr s s' ↔ W.joined.tr s s' :=
  proof_apart_tr_iff

/-- The finite runs are the same. -/
theorem reach_apart_iff {s s' : St} : (W.apart F).Reach s s' ↔ W.joined.Reach s s' :=
  proof_reach_apart_iff

/-- If no move of the second kind is marked, the infinite runs are the same. -/
theorem inf_apart_false_iff {s : St} :
    (W.apart fun _ => False).Inf s ↔ W.joined.Inf s :=
  proof_inf_apart_false_iff

theorem sreach_apart {s s' : St} (h : (W.apart F).SReach s s') : W.joined.SReach s s' :=
  Sys.rtg_mono (fun _ _ h => Or.inl h) h

/-- A divergence with the steps of the first kind is a divergence. -/
theorem div_joined_of_apart {s : St} (h : (W.apart F).Div s) : W.joined.Div s :=
  Sys.div_of (R := Eq) (fun _ _ u' e hs => ⟨u', e ▸ Or.inl hs, rfl⟩)
    (fun _ _ e hb => e ▸ Or.inl hb) rfl h

/-- Infinitely many steps of the second kind are a divergence. -/
theorem div_joined_of_infB {s : St} (h : W.InfB s) : W.joined.Div s :=
  proof_div_joined_of_infB h

/-- **The cases of a divergence.**  A divergence of the system with both kinds of steps is, after
some steps, a divergence with the steps of the first kind, or a thread of the second kind at `⊥`;
or it has infinitely many steps of the second kind. -/
theorem div_cases (F : St → Prop) {s : St} (h : W.joined.Div s) :
    (∃ s', W.joined.SReach s s' ∧ (W.apart F).Div s') ∨
      (∃ s', W.joined.SReach s s' ∧ W.bot₂ s') ∨ W.InfB s :=
  proof_div_cases F h

/-- Infinitely many steps of the second kind, in states of `F`, are an infinite run of the system
in which they are moves. -/
theorem inf_apart_of_infB (hF : ∀ s s', F s → (W.a s s' ∨ W.b s s') → F s') {s : St} (hs : F s)
    (h : W.InfB s) : (W.apart F).Inf s :=
  proof_inf_apart_of_infB hF hs h

/-- An infinite run of the system in which the steps of the second kind are moves, where no
move of the environment is marked, comes to a state of `F` from which it is infinite. -/
theorem inf_apart_reach (hm : ∀ s s', ¬ W.m s true s') {s : St} (h : (W.apart F).Inf s) :
    ∃ s₁, W.joined.Reach s s₁ ∧ F s₁ ∧ (W.apart F).Inf s₁ :=
  proof_inf_apart_reach hm h

/-- In states of `F`, from which the environment has no move, an infinite run of the system in
which the steps of the second kind are moves is a divergence. -/
theorem div_of_inf_apart (hF : ∀ s s', F s → (W.a s s' ∨ W.b s s') → F s')
    (hm : ∀ s acc s', F s → ¬ W.m s acc s') {s : St} (hs : F s) (h : (W.apart F).Inf s) :
    W.joined.Div s :=
  proof_div_of_inf_apart hF hm hs h

end Sys3

end SSA
