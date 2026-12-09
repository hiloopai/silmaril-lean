module

public import Silmaril.Formats.Parser.Bounded.Span.Thms
public import Silmaril.Formats.Xml.Adapter.Thms
public import Silmaril.Formats.Xml.Located.Thms

@[expose] public section

/-!
# Bounded parser families: an XML example

The only module of this topic that mentions a format.  It wraps the existing
XML byte parser (`Silmaril.Formats.Xml.parseWithError`, default limits) in an
external length budget.  The intended relation is that parser's graph,
`Adapter.xmlRel`; nothing here is a claim about the XML 1.0 or Namespaces
specifications beyond what that parser already implements.

Exhaustion is proved for this family, not assumed: a budget of at least the
input length reaches every accepted document.  The located empty-root profile
of `Silmaril.Formats.Xml.Located` is a bounded span of the same relation and
maps into the family's exact span.
-/

namespace Silmaril.Formats.Parser.Bounded.Examples

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Bounded
open Silmaril.Formats.Xml

/-- The XML parser under an external byte budget.  Unsupported encodings and
internal DTD subsets are reported as `unsupported`, not as rejections. -/
def xmlRun (fuel : Nat) (bytes : Bytes) : Outcome Document :=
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

theorem xmlRun_eq_success {fuel : Nat} {bytes : Bytes} {document : Document} :
    xmlRun fuel bytes = .success document ↔
      bytes.length ≤ fuel ∧ parseWithError bytes = .ok document := by
  unfold xmlRun
  split <;> rename_i hfuel
  · simp only [reduceCtorEq, false_iff, not_and]; omega
  · constructor
    · intro h
      split at h
      · cases h; exact ⟨by omega, by assumption⟩
      · split at h <;> cases h
    · rintro ⟨-, h⟩; simp [h]

theorem xmlRun_eq_rejected {fuel : Nat} {bytes : Bytes} (h : xmlRun fuel bytes = .rejected) :
    ∃ e, parseWithError bytes = .error e := by
  unfold xmlRun at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact ⟨_, by assumption⟩

/-- The fuel-indexed XML family. -/
def xmlFamily : Family Bytes Nat Document where
  run := xmlRun
  intended := Adapter.xmlRel
  sound _ _ _ h := by
    simp [Adapter.xmlRel_iff, parse?, (xmlRun_eq_success.mp h).2, Except.toOption]
  certifiedReject _ _ h document hd :=
    have ⟨_, he⟩ := xmlRun_eq_rejected h
    Adapter.not_accepts_xmlRel_of_error he ⟨document, hd⟩

/-- Precision: a larger budget keeps every success. -/
theorem xmlFamily_precise {i j : Nat} (hij : i ≤ j) : xmlFamily.Precise i j :=
  fun _ _ h => have ⟨hi, hp⟩ := xmlRun_eq_success.mp h
    xmlRun_eq_success.mpr ⟨Nat.le_trans hi hij, hp⟩

/-- The fuel-indexed family is ordered by its budget. -/
def xmlOrdered : OrderedFamily Bytes Nat Document where
  toFamily := xmlFamily
  support_mono _ _ hij := xmlFamily.precise_support (xmlFamily_precise hij)

/-- Exhaustion holds for this family: a budget of the input length suffices. -/
theorem xmlFamily_exhaustive : xmlFamily.Exhaustive := by
  intro bytes document h
  refine ⟨bytes.length, xmlRun_eq_success.mpr ⟨le_rfl, ?_⟩⟩
  change parse? bytes = some document at h
  rw [parse?] at h
  cases hp : parseWithError bytes <;> simp_all [Except.toOption]

/-- The union of all budget levels is exactly the existing parser relation. -/
theorem xmlFamily_iSup_support :
    (⨆ i, xmlFamily.support i) = FixedAST.of Adapter.xmlRel :=
  xmlFamily.iSup_support_eq_intended_iff.mpr xmlFamily_exhaustive

/-- The located empty-root profile as a bounded span of the same relation. -/
def locatedBounded : BoundedSpan xmlFamily.intended :=
  ⟨locatedSpan, located_support_le_xml⟩

/-- Located witnesses map into the exact span of the family. -/
def locatedToExact : locatedSpan ⟶ (xmlFamily.exactSpan xmlFamily_exhaustive).span :=
  ParseCST.ofRelLift _ (by
    rw [xmlFamily_iSup_support]; exact located_support_le_xml)

/-- An input longer than the budget is out of budget, not rejected. -/
example (bytes : Bytes) (h : 0 < bytes.length) : xmlRun 0 bytes = .outOfBudget := by
  simp [xmlRun, h]

/-- `unsupported` is a distinct verdict and carries no rejection theorem. -/
def unsupportedExample : Family Unit Nat Unit where
  run _ _ := .unsupported
  intended _ _ := True
  sound _ _ _ h := by cases h
  certifiedReject _ _ h := by cases h

example : unsupportedExample.run 0 () = .unsupported := rfl

/-- A family can gain a level after it is defined. -/
def xmlWithPlaceholderLevel : Family Bytes (Option Nat) Document :=
  xmlFamily.addLevel (fun _ => .outOfBudget) (by intro _ _ h; cases h) (by intro _ h; cases h)

end Silmaril.Formats.Parser.Bounded.Examples
