module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Check
public import Mathlib.Data.List.Forall2

/-! # Ordered comparison of the Word kernel export and the linked assertion list -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) (C : Linked.Ctors d c.shapes)

def key? (q : Obligation (world d)) : Option String :=
  match q.kind, q.key with
  | .assertion, ["Word", k] => some k
  | _, _ => none

def keys := d.development.obligations.filterMap (key? d)

def Verified (k : String) (xs : Fields) : Prop :=
  ∃ m : Match d c C k xs, m.source.claim.run = true

def Ordered (rows : List Fields) : Prop :=
  (d.development.obligations.map (·.key)).Nodup ∧ List.Forall₂ (Verified d c C) (keys d) rows

def compareRows (keep : List Key) (rd : Reader d) (rs : List (Σ a, Role d a)) :
    (names : List String) → (rows : List Fields) →
    Except String (PLift (List.Forall₂ (Verified d c C) names rows))
  | [], [] => .ok ⟨.nil⟩
  | [], _ :: _ => .error "unexpected trailing Word assertion"
  | k :: _, [] => .error s!"missing Word.{k}"
  | k :: names, xs :: rows => do
    let some m := match? d c C keep rd rs k xs | .error s!"unmatched Word.{k}"
    let v := Observations.run d rd m.source.claim
    if h : v.val = true then
      let tail ← compareRows keep rd rs names rows
      return ⟨.cons ⟨m, v.property.symm.trans h⟩ tail.down⟩
    else .error s!"false Word.{k}"

def retained (t : Surface.Target) (rows : List Fields) :=
  (rows.flatMap (keep t)).eraseDups

/-- Derive the order from the obligations. The native rows only suggest
dependencies to retain. Every use has its own identity or operand check. -/
def check (rd : Reader d) (rows : List Fields) : Except String (PLift (Ordered d c C rows)) :=
  if h : (d.development.obligations.map (·.key)).Nodup then
    (compareRows d c C (retained t rows) rd (roles d c) (keys d) rows).map fun p => ⟨h, p.down⟩
  else .error "nonunique obligation key"

theorem ordered {rd rows} (ok : (check d c C rd rows).isOk) : Ordered d c C rows := by
  cases h : check d c C rd rows with
  | error _ => rw [h] at ok; cases ok
  | ok v => exact v.down

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
