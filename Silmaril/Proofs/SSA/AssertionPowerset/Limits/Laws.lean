module

public import Silmaril.SSA.AssertionPowerset.Limits.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Limits.Proofs

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

theorem valid (S : Set State) : (spec S).Valid := by
  intro f a e
  exact triple_mono (triple_ret (fun _ => Set.univ) PUnit.unit) (Set.subset_univ _) fun _ => le_rfl

private theorem perform_ret (S : Set State) (γ x) : (spec S).run perform γ x = ret .unit := by
  change seq (ret PUnit.unit) (fun _ => ret PUnit.unit) = _
  rw [ret_seq]

theorem missing_contract :
    (spec ∅).Equivalent perform perform ⊤ ⊤ ∧
      ¬ (spec ∅).Proves (spec ∅).noSchemas true perform perform ⊤ ⊤ := by
  constructor
  · intro γ x
    rw [perform_ret]
    exact ⟨triple_ret _ _, triple_ret _ _, fun _ _ _ _ _ => rfl⟩
  · intro eq
    have d := Spec.der_need ((Spec.proves_typed eq).1 PUnit.unit PUnit.unit)
    obtain ⟨_, _, ⟨_, _, hp, _⟩, _⟩ := d (show (emp : State) ∈ Set.univ from trivial)
    exact hp

private theorem perform_der (γ x) :
    (spec Set.univ).Der false perform γ x Set.univ (fun _ => Set.univ) := by
  apply Spec.der_iff.mpr
  intro h _
  exact ⟨(), {emp}, ⟨h, emp, trivial, rfl, join_emp h⟩, fun _ _ _ => trivial⟩

private theorem spin_bot (C : Spec State sig) (γ x) : C.run spin γ x = ⊥ := by
  unfold Spec.run spin
  rw [Spec.eval_fix]
  let c : C.Exit block → Beh State (C.Exit block ⊕ C.Exit block) := fun a => ret (.inr a)
  have e : dagger c = ⊥ := le_bot_iff.mp (dagger_le c ⊥ (by
    intro a
    rw [show c a = ret (.inr a) from rfl, ret_seq]
    exact le_rfl))
  change seq (dagger c x) _ = ⊥
  rw [e]
  exact bot_seq _

theorem sim_not_conservative :
    (spec Set.univ).Proves (spec Set.univ).noSchemas false spin (perform.ssubst spin) ⊤ ⊤ ∧
      ¬ LEqv spin (perform.ssubst spin) := by
  constructor
  · intro γ x
    let C := spec Set.univ
    let K : Post State (C.Exit block) := fun _ => Set.univ
    let t : Lbl sig [] (.prod block block) block := .snd .stoup
    have dt (a : C.Exit block) : C.Der false t γ a (K a) (Sum.elim K K) :=
      .snd (.stoup (C := C) (L := .prod block block) (x := .inr a) (Q := Sum.elim K K))
    refine Spec.EqDer.sim K K K (fun _ => .stoup (Q := K)) dt dt (perform_der γ) ?_
    intro a
    have h : Spec.Plain (t.ssubst (Spec.back perform)) (perform.ssubst t) :=
      .snd_pair (.fst .stoup) (perform.ssubst t)
    refine .step (.plain h) ((Spec.step_der (.plain h) _ _).mpr ?_)
    exact (Spec.step_der (.plain (.slet_beta t perform)) _ _).mp (.slet K (perform_der γ a) dt)
  · intro l
    have e := congrArg (fun k => (k PUnit.unit PUnit.unit).1) (Spec.eval_eq (C := separator) l)
    change separator.run spin .unit .unit = _ at e
    rw [spin_bot, Spec.eval_ssubst] at e
    have fault : separator.run perform .unit .unit = ⊤ := by
      funext h
      rfl
    rw [fault] at e
    exact WithTop.coe_ne_top (congrFun e emp)

theorem rewrite_not_conservative :
    (spec Set.univ).Proves (spec Set.univ).noSchemas false (jump false) (jump true) ⊤ ⊤ ∧
      ¬ LEqv (jump false) (jump true) := by
  constructor
  · intro γ x
    cases x
    unfold jump
    refine Spec.lift_steps (.app (C := spec Set.univ) .stoup (.pop false .unit)) (.app (C := spec Set.univ) .stoup (.pop true .unit)) ?_
    simp only [Interp.interpP]
    exact .refl (.stoup (Q := fun _ => Set.univ))
  · intro h
    have e := congrArg (fun k => (k PUnit.unit PUnit.unit).1 emp) (Spec.eval_eq (C := separator) h)
    change Catastrophic.pure (separator.interp.interpP (SSA.Tm.pop (S := sig) (Γ := []) false .unit) .unit, (emp : State)) =
      Catastrophic.pure (separator.interp.interpP (SSA.Tm.pop (S := sig) (Γ := []) true .unit) .unit, (emp : State)) at e
    simp only [Interp.interpP] at e
    change Catastrophic.pure (false, (emp : State)) = Catastrophic.pure (true, emp) at e
    have := congrArg (Catastrophic.wp (fun p => p.1 = false)) e
    simp at this

end Silmaril.SSA.AssertionPowerset.Limits.Proofs
