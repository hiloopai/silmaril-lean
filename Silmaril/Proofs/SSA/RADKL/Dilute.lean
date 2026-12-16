module

public import Silmaril.Proofs.SSA.RADKL.Boundary
import Mathlib.Tactic.NormNum

/-! Dilute can split an *environment* message. Specialize the rule to
a pure return so the new local publication is unambiguously abstract. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Boundary

private theorem less : old.view ≤ repeatMsg.view := fun _ => by norm_num [old, repeatMsg, recent]

private theorem dov : Dovetail old repeatMsg :=
  ⟨rfl, rfl, less, by norm_num [old, Msg.time], by norm_num [repeatMsg, recent, Msg.time]⟩

private theorem ne : repeatMsg ≠ old :=
  fun eq => (ne_of_gt (dov.2.1.trans_lt dov.2.2.2.2)) (congrArg Msg.time eq)

private theorem ok : diluted.Valid := by
  classical
  let μ : Mem 1 Bool := {old, repeatMsg}
  have hm : ValidMem μ := by
    refine one ⟨old, by simp [μ]⟩ ?_ ?_
    · simp [μ, old, repeatMsg, recent, Msg.time]
    · simp [μ, old, repeatMsg, recent, Msg.time]
  have ha := valid_initial.causal old (by simp [initial])
  have hw := hm.causal repeatMsg (by simp [μ])
  change Trace.Valid ⟨_, [(initial, μ)], _⟩
  refine ⟨?_, by simp, by simpa, ⟨(initial, μ), by simp, hw⟩, less, ?_⟩
  · simp [valid_initial, hm, show initial ⊆ μ by simp [initial, μ]]
  · rintro s hit m mem new
    have eq := List.mem_singleton.mp hit
    subst s
    have : m = repeatMsg := by simpa [μ, initial] using
      (Finset.mem_insert.mp mem).resolve_left (fun h => new (by simp [initial, h]))
    subst m
    exact ⟨less, le_rfl, by norm_num [old, repeatMsg, recent, Msg.time]⟩

private theorem shifted : pull repeatMsg old.view = repeatMsg.view := by
  funext i
  have eq : i = 0 := Subsingleton.elim _ _
  simp [pull, repeatMsg, old, recent, Msg.time, eq]

theorem dilute_return : Abstract skip diluted false ∧ diluted.Active := by
  classical
  let site : Site 1 Bool := ⟨old.view, [], initial, ∅, [], repeatMsg.view⟩
  let m := pulled repeatMsg old
  have hm : ValidMem {m} := by
    refine one ⟨m, by simp⟩ ?_ (by simp)
    simp only [Finset.mem_singleton, forall_eq, Msg.time, m, pulled, shifted]
    norm_num [old, repeatMsg, recent]
  have same : pull repeatMsg repeatMsg.view = repeatMsg.view := by
    funext i
    simp [pull, repeatMsg, recent]
  have left : (site.fill [old]).pulled repeatMsg = diagonal m.view [{m}] m.view := by
    simp [diagonal, Site.fill, Trace.pulled, site, initial, m, pulled, shifted, same]
  have right : site.fill [old, repeatMsg] = diluted := by simp [site, Site.fill, diluted]
  have step : AbstractStep (diagonal m.view [{m}] m.view) diluted := by
    rw [← left, ← right]
    exact .dilute site old repeatMsg (by simp [Site.fresh, site]) (by simp [Site.fresh, site])
      (by simp [site, initial, ne]) dov rfl
  have base : Abstract skip (diagonal m.view [{m}] m.view) false :=
    .seed (sound .ret hm (hm.causal m (by simp)))
  exact ⟨.step base step ok, step.active base.valid⟩

end SSA.RADKL.Proofs
