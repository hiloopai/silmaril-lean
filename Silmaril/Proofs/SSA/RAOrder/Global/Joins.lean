module

public import Silmaril.SSA.RAOrder.Global.Defs

/-! Oppositely oriented joins on Neel Krishnaswami's RA machine.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Global.Proofs
open Nom Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ ρ : A} {h k : WStore A V} {U T : View A}
  {c d : Tree (raSig A V).R X} {B : Finset A}

theorem join_step_iff (s : Tree.FinSupp A c) :
    (raW A V).Step (joinThen τ ρ c) h B d k ↔ B = ∅ ∧ d = c ∧ τ ≠ ρ ∧
      ∃ U T, h.val.val τ = some (.view U) ∧ h.val.val ρ = some (.view T) ∧
        k.val = (h.val.put ρ none).put τ (some (.view (U ⊔ T))) := by
  constructor
  · intro st
    obtain ⟨_, _, hs, hm, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
    obtain ⟨empty, ne, _, _, _, _, u, t, ⟨U, T, rfl, rfl, rfl, rfl⟩, put⟩ :=
      relStep_mem hs hm sub
    exact ⟨empty, eq, ne, U, T, u, t, put⟩
  rintro ⟨rfl, eq, ne, U, T, u, t, put⟩
  subst d
  have out : Out τ ρ joinF h.val () k.val :=
    ⟨ne, _, _, _, _, u, t, ⟨U, T, rfl, rfl, rfl, rfl⟩, put⟩
  have step : (raMachine A V).Step (joinThen τ ρ c) h.val ∅ c k.val :=
    Step.node_fin (Tree.finSupp_node_const _ s) (b := ()) (relStep_some ⟨(), _, out⟩)
      ⟨(), _, out, rfl⟩
  obtain ⟨_, same, st⟩ := step.sub ra_keeps
  rwa [Subtype.ext same] at st

theorem step_exists (ne : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) (sc : Tree.FinSupp A c) :
    ∃ k, (raW A V).Step (joinThen τ ρ c) h ∅ c k := by
  have o : Out τ ρ joinF h.val () ((h.val.put ρ none).put τ (some (.view (U ⊔ T)))) :=
    ⟨ne, _, _, _, _, a, b, ⟨U, T, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨⟨_, h.wf.join o⟩, (join_step_iff sc).mpr ⟨rfl, rfl, ne, U, T, a, b, rfl⟩⟩

theorem join_safe (ne : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) (ok : ∀ k, ¬ (raW A V).Faults c k) :
    ¬ (raW A V).Faults (joinThen τ ρ c) h := by
  intro bad
  rcases faults_node bad with fault | ⟨_, _, _, st, tail⟩
  · exact sub_step_ne_none.mpr (join_ne_none_iff.mpr ⟨ne, U, T, a, b⟩) fault
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
  exact ok _ tail

theorem supported_bot : Tree.FinSupp A (⊥ : Tree (raSig A V).R Unit) :=
  ⟨∅, fun π _ => Tree.smul_bot π⟩

theorem supported (τ ρ : A) : Tree.FinSupp A (joinBot (V := V) τ ρ) :=
  Tree.finSupp_node_const _ supported_bot

theorem joinBot_out (ne : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) :
    ¬ (raW A V).Faults (joinBot τ ρ) h ∧ (raW A V).Diverges (joinBot τ ρ) h ∧
      ∀ o, ¬ (raW A V).ExitsTo (joinBot τ ρ) h o := by
  obtain ⟨k, st⟩ := step_exists ne a b supported_bot
  refine ⟨join_safe ne a b (fun _ => (raW A V).not_faults_bot),
    Diverges.step st (raW A V).diverges_bot, ?_⟩
  rintro _ ⟨_, _, _, run, _⟩
  obtain ⟨_, _, _, _, first, tail, _⟩ := exits_node run
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := first.node_inv
  exact (raW A V).not_exits_bot tail

private theorem compare (τ ρ : A) (h : WStore A V) :
    (raW A V).RefAt (joinBot τ ρ) (joinBot ρ τ) h := by
  by_cases bad : (raW A V).step ⟨.join, (ρ, τ)⟩ h = none
  · exact .inl (faults_node_none bad)
  obtain ⟨ne, T, U, b, a⟩ := join_ne_none_iff.mp (sub_step_ne_none.mp bad)
  obtain ⟨ok, _, no⟩ := joinBot_out ne.symm a b
  exact .inr ⟨ok, fun o e => (no o e).elim, fun _ => (joinBot_out ne b a).2.1⟩

theorem global_agreement (τ ρ : A) :
    (raW A V).Agree (joinBot τ ρ) (joinBot ρ τ) Set.univ :=
  fun _ _ _ w _ => out_eq_iff_refAt.mpr ⟨compare τ ρ w, compare ρ τ w⟩

end SSA.RAOrder.Global.Proofs
