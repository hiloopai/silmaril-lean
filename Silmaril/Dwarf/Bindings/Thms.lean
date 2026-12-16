module

public import Silmaril.Dwarf.Bindings.Defs
import Silmaril.Proofs.Dwarf.Bindings.Validation

/-! # Scope containment, unique lookup and agreement with independent state -/

public section
namespace Silmaril.Dwarf.Bindings

theorem Span.exclusive {s t : Span} {pc : Nat}
    (h : s.Disjoint t) (hs : s.Contains pc) : ¬t.Contains pc := by
  unfold Span.Disjoint Span.Contains at *
  omega

theorem Ranges.covers_of_fits {child parent : Ranges} {pc : Nat}
    (fits : child.Fits parent) (h : child.Covers pc) : parent.Covers pc :=
  Proofs.Dwarf.Bindings.covers_of_fits fits h

theorem Scope.active_of_covers {s : Scope} {pc : Nat} (valid : s.Valid)
    (h : s.code.Covers pc) : s.Active pc :=
  Proofs.Dwarf.Bindings.active_of_covers valid h

/-- No later range is trimmed, even if its addresses are lower. -/
theorem StartScope.skip_covers (n : Nat) (s : Span) (rest : Ranges) (pc : Nat) :
    ((StartScope.skip n).extent (s :: rest)).Covers pc ↔
      (s.lo + n ≤ pc ∧ pc < s.hi) ∨ rest.Covers pc := by
  simp [StartScope.extent, Ranges.Covers, Span.Contains]

theorem lookup_iff (rows : Result (List Binding)) (pc : Nat) (key : Key) (b : Binding) :
    lookup rows pc key = .ok b ↔
      ∃ xs, rows = .ok xs ∧ ValidBindings xs ∧ Unique xs (Binding.Matches pc key) b :=
  Proofs.Dwarf.Bindings.lookup_iff rows pc key b

theorem lookup_ambiguous (xs : List Binding) (pc : Nat) (key : Key) (h : ValidBindings xs) :
    lookup (.ok xs) pc key = .error .ambiguous ↔
      ∃ a ∈ xs, ∃ b ∈ xs, Binding.Matches pc key a ∧ Binding.Matches pc key b ∧ a ≠ b :=
  Proofs.Dwarf.Bindings.select_ambiguous xs ValidBindings _ h
    (Proofs.Dwarf.Bindings.consistent_nodup h.2)

theorem lookup_active {rows : Result (List Binding)} {pc : Nat} {key : Key} {b : Binding}
    (h : lookup rows pc key = .ok b) : b.owner.Active pc :=
  Proofs.Dwarf.Bindings.lookup_active h

variable {α : Type}

/-- Two identical errors cannot count as agreement. -/
theorem compare_iff [DecidableEq α] (claim truth : Result α) :
    compareWith claim truth = .ok () ↔ ∃ v, claim = .ok v ∧ truth = .ok v :=
  Proofs.Dwarf.Bindings.compare_iff claim truth

/-- Soundness and completeness for this slice, query and snapshot. -/
theorem validate_iff [DecidableEq α] (rows : Result (List Binding)) (pc : Nat) (key : Key)
    (recover : Binding → Result α) (truth : Result (Observation α)) :
    validate rows pc key recover truth = .ok () ↔ Correct rows pc key recover truth :=
  Proofs.Dwarf.Bindings.validate_iff rows pc key recover truth

/-- Discharge a symbolic execution obligation using a verified lookup and recovery. -/
theorem correct_iff_of_lookup [DecidableEq α] {rows : Result (List Binding)} {pc : Nat}
    {key : Key} {b : Binding} {recover : Binding → Result α} {v : α}
    (found : lookup rows pc key = .ok b) (read : recover b = .ok v)
    (truth : Result (Observation α)) :
    Correct rows pc key recover truth ↔ truth = .ok (b.observe v) := by
  rw [← validate_iff]
  simp [validate, found, bind, Except.bind, read, compare_iff]

theorem lookupCall_iff (rows : Result (List CallSite)) (key : CallKey) (s : CallSite) :
    lookupCall rows key = .ok s ↔
      ∃ xs, rows = .ok xs ∧ ValidCalls xs ∧ Unique xs (fun c => key.matches c = true) s :=
  Proofs.Dwarf.Bindings.lookupCall_iff rows key s

theorem lookupCall_ambiguous (xs : List CallSite) (key : CallKey) (h : ValidCalls xs) :
    lookupCall (.ok xs) key = .error .ambiguous ↔
      ∃ a ∈ xs, ∃ b ∈ xs, key.matches a = true ∧ key.matches b = true ∧ a ≠ b :=
  Proofs.Dwarf.Bindings.select_ambiguous xs ValidCalls _ h
    (Proofs.Dwarf.Bindings.consistent_nodup h.2)

theorem call_active {rows : Result (List CallSite)} {pc : Nat} {s : CallSite}
    (h : lookupCall rows (.instruction pc) = .ok s) : s.owner.Active pc :=
  Proofs.Dwarf.Bindings.call_active h

theorem validateCall_iff (rows : Result (List CallSite)) (key : CallKey)
    (truth : Result CallObservation) :
    validateCall rows key truth = .ok () ↔ CorrectCall rows key truth :=
  Proofs.Dwarf.Bindings.validateCall_iff rows key truth

theorem Coordinates.resolve_iff (c : Coordinates) (policy : FilePolicy) (files : Nat → Result α)
    (withColumn : Bool) (p : SourcePoint α) :
    c.resolve policy files withColumn = .ok p ↔ c.Denotes policy files withColumn p :=
  Proofs.Dwarf.Bindings.resolve_iff c policy files withColumn p

theorem Coordinates.compare_iff [DecidableEq α] (c : Coordinates) (policy : FilePolicy)
    (files : Nat → Result α) (withColumn : Bool) (truth : Result (SourcePoint α)) :
    compareWith (c.resolve policy files withColumn) truth = .ok () ↔
      ∃ p, c.Denotes policy files withColumn p ∧ truth = .ok p := by
  simp only [Bindings.compare_iff, Coordinates.resolve_iff]

end Silmaril.Dwarf.Bindings
end
