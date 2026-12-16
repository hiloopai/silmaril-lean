module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Traces
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Recording
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.External
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Replay

/-! # Forgetting recorded exchanges recovers native may-behaviour -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption
open Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.SSA.IndexedLambdaSSA.Nested.Trace
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {I : Φ → Value α → σ → Value α → σ → Prop}
  {F : Φ → Value α → σ → σ → Prop} {D : Φ → Value α → σ → Prop}
  {r q : LambdaSSA.Region Φ} {env : LambdaSSA.Semantics.Env α}
  {s t : σ} {f : Φ} {v : Value α} {j : Nat}

local notation "B" => binary I F D env

theorem return_iff :
    LambdaSSA.Semantics.Region.Eval I env r s j v t ↔
      ∃ xs m, m 0 = s ∧ m xs.length = t ∧ B r (.finite m xs (.ret j v)) := by
  rw [← region_adequacy]
  constructor
  · exact record_run
  · rintro ⟨_, _, rfl, rfl, ok, path⟩
    exact ok.run path

theorem offer_iff :
    Requests I env r s f v t ↔
      ∃ xs m, m 0 = s ∧ m xs.length = t ∧ B r (.finite m xs (.call f v .pending)) := by
  constructor
  · rintro ⟨k, run⟩
    obtain ⟨xs, m, hs, ht, ok, path⟩ := record_run run
    exact ⟨xs, m, hs, ht, ok, ⟨k, path⟩, trivial⟩
  · rintro ⟨_, _, rfl, rfl, ok, ⟨k, path⟩, _⟩
    exact ⟨k, ok.run path⟩

theorem internal_record_iff :
    LambdaSSA.Semantics.Diverges I (.region env r s) ↔
      (∃ xs m, m 0 = s ∧ B r (.finite m xs .silent)) ∨ (∃ xs m, m 0 = s ∧ B r (.infinite m xs)) := by
  rw [native_forever_iff]
  constructor
  · intro h
    rcases record_forever h with ⟨xs, m, b, hs, ok, path, spin⟩ | h
    · exact .inl ⟨xs, m, hs, ok, b, path, spin⟩
    · exact .inr h
  · rintro (⟨xs, m, rfl, ok, b, path, spin⟩ | ⟨xs, m, rfl, ok, c, t, hc, ht, path, _⟩)
    · exact ok.forever (((spins_iff (finite_end xs)).mpr spin).prepend path)
    · exact ok.forever ⟨c, t, hc, ht, path⟩

theorem native_of_traces (h : B r = B q) : native I F D env r = native I F D env q := by
  have offer {s f v t} : Requests I env r s f v t ↔ Requests I env q s f v t := by
    simp only [offer_iff (F := F) (D := D), h]
  ext <;> simp only [native]
  · simp only [return_iff (F := F) (D := D), h]
  · simp only [fault_requests_iff, offer]
  · simp only [external_cases, internal_record_iff (F := F) (D := D), h, offer]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace
