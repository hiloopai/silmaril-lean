module

public import Silmaril.Formats.Parser.Bounded.Thms
public import Silmaril.Formats.Xml.Defs

@[expose] public section

namespace Silmaril.Formats.Parser.Bounded.Examples

open Silmaril.Formats.Parser.Bounded
open Silmaril.Formats.Tokenization
open Silmaril.Formats.Xml

/-- A fuel-indexed wrapper around the existing XML parser.

The XML implementation derives internal loop fuel from the input.  This
wrapper adds an external operational budget and keeps its observations
distinct.  The family relation is the union of successful executions.  A
format adapter can replace this intended relation with a separately stated
grammar relation once its completeness theorem is available. -/
def xmlRun (fuel : Nat) (bytes : Silmaril.Formats.Tokenization.Bytes) : Outcome Document :=
  if fuel < bytes.length then
    .outOfBudget
  else
    match parseWithError bytes with
    | .ok document => .success document
    | .error error =>
        match error.kind with
        | .unsupportedEncoding _ | .unsupportedInternalSubset => .unsupported
        | .fuelExhausted => .outOfBudget
        | _ => .rejected

def xmlFamily : Family Silmaril.Formats.Tokenization.Bytes Nat Document where
  run := xmlRun
  intended bytes document := ∃ fuel, xmlRun fuel bytes = .success document
  sound fuel bytes document h := ⟨fuel, h⟩
  certifiedReject fuel bytes h := by
    intro document ⟨fuel', hf⟩
    unfold xmlRun at h hf
    split at h <;> split at hf <;> simp_all

theorem xmlRun_stable {i j : Nat} {bytes : Silmaril.Formats.Tokenization.Bytes}
    {document : Document} (hij : i ≤ j)
    (h : xmlRun i bytes = .success document) :
    xmlRun j bytes = .success document := by
  by_cases hi : i < bytes.length
  · simp [xmlRun, hi] at h
  · have hj : ¬ j < bytes.length := fun hj => hi (lt_of_le_of_lt hij hj)
    simp [xmlRun, hi, hj] at h ⊢
    exact h

/-- Unsupported is a distinct observation and carries no rejection theorem. -/
def unsupportedExample : Family Unit Nat Unit where
  run _ _ := .unsupported
  intended _ _ := True
  sound _ _ _ h := by cases h
  certifiedReject _ _ h := by cases h

example : unsupportedExample.run 0 () = .unsupported := rfl

/-- An input longer than the external budget reports out-of-budget first. -/
example (bytes : Silmaril.Formats.Tokenization.Bytes) (h : 0 < bytes.length) :
    xmlRun 0 bytes = .outOfBudget := by
  simp [xmlRun, h]

/-- A family can be extended with a new level after its original definition. -/
def xmlWithPlaceholderLevel :
    Family Silmaril.Formats.Tokenization.Bytes (Option Nat) Document :=
  xmlFamily.addLevel (fun _ => .outOfBudget)
    (by intro _ _ h; cases h)
    (by intro _ h; cases h)

end Silmaril.Formats.Parser.Bounded.Examples
