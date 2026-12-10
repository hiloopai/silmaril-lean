module

public import Silmaril.Formats.Sqlite.Vacuum.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum

theorem compactInto_roundTrip {source : Bytes} {opt : Options} {result : Result}
    (h : compactInto source opt = .ok result) :
    ∃ input output, decodeSupported source = .ok input ∧
      decodeSupported result.bytes = .ok output ∧ output.observation = input.observation := by
  unfold compactInto at h
  cases hs : decodeSupported source with
  | error e => simp [bind, Except.bind, hs] at h
  | ok input =>
    cases he : encodeSupported input opt with
    | error e => simp [bind, Except.bind, hs, he] at h
    | ok bytes =>
      cases ho : decodeSupported bytes with
      | error e => simp [bind, Except.bind, hs, he, ho] at h
      | ok output =>
        by_cases eq : output.observation = input.observation
        · simp [bind, Except.bind, hs, he, ho, eq, pure, Except.pure] at h
          subst result
          exact ⟨input, output, rfl, ho, eq⟩
        · simp [bind, Except.bind, hs, he, ho, eq, throw] at h

end Silmaril.Proofs.Formats.Sqlite.Vacuum
