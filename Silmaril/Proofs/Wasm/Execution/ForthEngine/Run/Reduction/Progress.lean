module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Defs

/-! # Step simulations and progress of the independent call semantics -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core
variable {S T : Type} {call : S → S → Result → Prop} {target : T → T → Result → Prop}
  {ready : S → Prop} {R : S → T → Prop} {s t : S} {u : T} {fuel : Option Nat} {k : Nat} {r : Result}

theorem simulate (h : Executes call fuel k s t r)
    (step : ∀ {s t u r}, R s u → call s t r → ∃ v, target u v r ∧ R t v) (repr : R s u) :
    ∃ v, Executes target fuel k u v r ∧ R t v := by
  induction h generalizing u with
  | pause => exact ⟨_, .pause, repr⟩
  | stop h hs =>
    obtain ⟨v, hv, hr⟩ := step repr h
    exact ⟨v, .stop hv hs, hr⟩
  | more h _ ih =>
    obtain ⟨v, hv, hr⟩ := step repr h
    obtain ⟨w, hw, hf⟩ := ih hr
    exact ⟨w, .more hv hw, hf⟩

theorem boundedProgress
    (next : ∀ s, ready s → ∃ t r, call s t r ∧ (Stops r ∨ (r = status 0 ∧ ready t)))
    (hs : ready s) (fuel : Nat) : ∃ k t r, Executes call (some fuel) k s t r := by
  induction fuel generalizing s with
  | zero => exact ⟨_, _, _, .pause⟩
  | succ n ih =>
    obtain ⟨t, r, h, stop | ⟨rfl, ht⟩⟩ := next s hs
    · exact ⟨_, _, _, .stop (fuel := some n) h stop⟩
    · obtain ⟨k, u, r, hr⟩ := ih ht
      exact ⟨_, _, _, .more h hr⟩

theorem driveProgress
    (next : ∀ s, ready s → ∃ t r, call s t r ∧ (Stops r ∨ (r = status 0 ∧ ready t)))
    (hs : ready s) : (∃ k t r, Executes call none k s t r) ∨
      InfiniteTrace (fun s t => call s t (status 0)) s := by
  by_cases he : ∃ k t r, Executes call none k s t r
  · exact .inl he
  right
  let I u := ready u ∧ ¬ ∃ k t r, Executes call none k u t r
  refine InfiniteTrace.coinduct I ?_ ⟨hs, he⟩
  rintro u ⟨hu, no⟩
  obtain ⟨v, r, hv, stop | ⟨rfl, ready'⟩⟩ := next u hu
  · exact absurd ⟨1, v, r, .stop (fuel := none) hv stop⟩ no
  · refine ⟨v, hv, ready', ?_⟩
    rintro ⟨k, t, r, rest⟩
    exact no ⟨_, _, _, .more hv rest⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
