module

public import Silmaril.Logic.Lem.Recursion.Source.Check

/-! # Private schemes for fresh members of a simultaneous list group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Unsigned
open Elaboration (Scope World)

abbrev Schemes := List (String × Elaboration.Signature)

/-- Preserve every earlier promise and lexical binding. The new names
are visible only while checking the original recursive declaration. -/
def scope (s : Scope) (adds : Schemes) : Scope :=
  {s with pending := s.pending ++ adds
          visible := .table s.visible.identity (s.visible.values ++ adds.map fun e => (e.1, s.key e.1))
            s.visible.modules s.visible.symbols}

theorem pending {s : Scope} {x sig} (adds : Schemes) (h : s.pending.lookup x = some sig) :
    (scope s adds).pending.lookup x = some sig := by simp [scope, List.lookup_append, h]

theorem visible {s : Scope} {x k} (adds : Schemes) (h : s.visible.values.lookup x = some k) :
    (scope s adds).visible.values.lookup x = some k := by
  change (s.visible.values ++ _).lookup x = _
  simp [List.lookup_append, h]

/-- A private scheme must have recoverable type arguments and tuple
boundaries. The ordinary header also checks global freshness and
distinct canonical keys for *all* members, including signed ones. -/
abbrev Fresh (w : World) (s : Scope) (e : String × Elaboration.Signature) : Prop :=
  s.available e.1 ∧ s.exports.values.lookup e.1 = none ∧ s.visible.values.lookup e.1 = none ∧
  s.visible.constructorAt [e.1] = none ∧ (w.familyAt (s.key e.1)).isNone ∧
  e.2.UsesParams ∧ TupleShape.clear e.2.result

end Silmaril.Logic.Lem.Recursion.Source.Unsigned
