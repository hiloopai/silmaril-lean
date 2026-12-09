module

public import Silmaril.Logic.Smt.Exchange.Defs

public section

namespace Silmaril.Proofs.Logic.Smt.Exchange

open Silmaril.Logic.Smt Silmaril.Logic.Smt.Exchange

private theorem checked_roundtrip {s : Script} {fs : List SE} {bs : List UInt8}
    (h : checkedBytes s fs = some bs) : Script.ofBytes? bs = some s := by
  dsimp only [checkedBytes] at h
  split at h
  · rename_i hread
    cases h
    exact hread
  · contradiction

theorem emit_roundtrip {s : Script} {bs : List UInt8} (h : emit s = some bs) : Script.ofBytes? bs = some s := by
  cases hf : forms s with
  | none => simp [emit, hf, Bind.bind, Option.bind] at h
  | some fs => exact checked_roundtrip (by simpa [emit, hf, Bind.bind, Option.bind] using h : checkedBytes s fs = _)

theorem request_roundtrip {s : Script} {values : Bool} {bs : List UInt8}
    (h : request s values = some bs) : Script.ofBytes? bs = some (requestScript s values) := by
  cases hf : forms s with
  | none => simp [request, hf, Bind.bind, Option.bind] at h
  | some fs =>
    simp only [request, hf, Bind.bind, Option.bind] at h
    cases values
    · simp only [Bool.false_eq_true, ite_false] at h
      exact checked_roundtrip h
    · simp only [ite_true] at h
      split at h
      · contradiction
      · exact checked_roundtrip h

theorem request_ordered {s : Script} {values : Bool} {bs : List UInt8}
    (h : request s values = some bs) : ordered s = true := by
  by_cases ho : ordered s = true
  · exact ho
  · simp [request, forms, ho, Bind.bind, Option.bind] at h

theorem request_holds_iff (s : Script) (values : Bool) (m : Model) : (requestScript s values).Holds m ↔ s.Holds m := by
  cases values <;> simp [requestScript, Script.Holds, Script.decls, Script.asserts, List.filterMap_append]

theorem acquired {s : Script} (r : CheckedModel s) {x : String} {ty : Ty} (h : (x, ty) ∈ s.decls) :
    ∃ v, r.values.lookup x = some v ∧ v.hasSort ty = true ∧ r.model x = v := by
  have hc := r.coverage
  simp only [covered, Bool.and_eq_true] at hc
  have hv := List.all_eq_true.mp hc.2 (x, ty) h
  cases he : r.values.lookup x with
  | none => simp [he] at hv
  | some v => exact ⟨v, rfl, by simpa [he] using hv, by simp [CheckedModel.model, modelOf, he]⟩

end Silmaril.Proofs.Logic.Smt.Exchange
