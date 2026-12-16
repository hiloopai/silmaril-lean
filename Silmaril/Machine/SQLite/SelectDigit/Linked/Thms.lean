module

public import Silmaril.Machine.SQLite.SelectDigit.Linked.Defs
public import Silmaril.Machine.SQLite.SelectDigit.Thms
public import Silmaril.Semantics.FunctionBag.Thms

/-! # From a checked binding and a provider contract to both grammar judgments -/

public section

namespace Silmaril.Machine.SQLite.SelectDigit.Linked

open Semantics.FunctionBag Formats.Grammar.Prefix Logic.Hoare
open Formats.Tokenization (Bytes)

theorem shape_valid : shape.Valid := by decide +kernel

theorem linked_valid : linked.flatten.Valid := linked.flatten_valid shape_valid

theorem resolves (k : Key) (p : Parser Nat) : lookup linked p (slot k) = some (code p k) := by
  cases k <;> rfl

/-- Both slot lookups must resolve, and the imported implementation must
meet the digit contract. This proves total correctness on every byte list. -/
theorem linked_verified {p : Parser Nat} (h : Models p digitSpec) : Bundle.Valid (goals linked p) := by
  let _ := verified h
  exact (grammar_verified p).resolve evaluator (lookup linked p) slot id (fun k => resolves k p)

/-- Conversely, the digit export exposes the provider's whole contract. -/
theorem linked_iff (p : Parser Nat) : Bundle.Valid (goals linked p) ↔ Models p digitSpec := by
  refine ⟨fun h => ?_, linked_verified⟩
  rw [show digitSpec = Spec.ofPrefix (grammar .digit) from spec_eq .digit]
  exact Contract.total_iff_models.mp (h.get .digit)

instance : Bundle.Valid (goals linked digit) := linked_verified digit_models

/-- A saved component survives every call, including SQL rejection. -/
theorem framed {F : Type} (k : Key) (x : Bytes × F) :
    (Implementation.carry ((Bundle.optional evaluator).run (lookup linked digit (slot k))) x).total
      (fun y => Contract.agrees (Spec.ofPrefix (grammar k)) x.1 y.1 ∧ y.2 = x.2) :=
  (Bundle.carry_total_iff ..).mpr
    (Implementation.Execution.total_iff.mp ((linked_verified digit_models).get k) x.1 trivial)

/-- A valid inventory alone does not make the caller executable. -/
theorem unlinked_invalid (p : Parser Nat) : ¬ Bundle.Valid (goals unlinked p) := by
  intro h
  obtain ⟨_, e, _⟩ := (Bundle.lookup_total_iff evaluator _ _ _ ⟨[], trivial⟩ _).mp (h.get .statement)
  cases e

end Silmaril.Machine.SQLite.SelectDigit.Linked
