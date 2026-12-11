module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.File
import all Init.Data.String.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Positive and negative source replays on both selectors -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
open Core
open scoped Shallow

-- Inspect the two permutations independently.
example : (orders.align 1).params 0 = 1 ∧ (orders.align 1).slots 0 = 1 := ⟨by lem_rfl, by lem_rfl⟩

-- The dictionaries have identical carriers but distinguishable methods.
private abbrev bools : TyEnv 2 := fun _ => ⟨Bool, false⟩

example (isa : Bool) :
    (exported isa 1).apply bools (fun _ => true, true) (fun _ => false, true) false true true = false := by
  cases isa <;> lem_rfl

example (isa : Bool) :
    (exported isa 1).apply bools (fun _ => true, true) (fun _ => false, true) true true true = true := by
  cases isa <;> lem_rfl

private def client := lem_files% ["use.lem" =>
"open import Routes
instance (Test bool)
  let probe x = x
end
instance forall 'a. (Test (list 'a))
  let probe x = false
end
assert l : left false false true
assert r : right false true false
assert miss : right true true false
assert back : right false true [false]
assert across : left false true [false]
"]

private def linked (isa : Bool) := Shallow.success
  (Elaboration.linkAfter (Classes.Adapter.hooks (cls isa) 64) (development isa) client.val)
  (by cases isa <;> lem_rfl)

private theorem outcomes (isa : Bool) :
    (linked isa).val.claims.map Elaboration.Claim.run = [true, true, false, true, false] := by
  cases isa <;> lem_rfl

private def annotated := lem_files% ["routes.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val left : forall 'a 'b. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
val right : forall 'b 'a. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
let rec left stop x y = if stop then probe x else right true x y
and right stop x y = if stop then probe (y : 'b) else left true x y
"]

private def missing := lem_files% ["routes.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val left : forall 'a 'b. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
val right : forall 'b 'a. Test 'b => bool -> 'a -> 'b -> bool
let rec left stop x y = if stop then probe x else right true x y
and right stop x y = if stop then probe y else left true x y
"]

private def swapped := lem_files% ["routes.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val left : forall 'a 'b. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
val right : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
let rec left stop x y = if stop then probe x else right true y x
and right stop x y = if stop then probe y else left true x y
"]

/-- First recover the two orderings from the actual reservations.
Distinguish prefix incompatibility from a failure inside a clause. -/
private def inspect (isa : Bool) (f : Surface.File) : Option (Option (Nat × Nat) × Bool) := do
  let some z := (layout? isa f).toOption | none
  let js := z.val.2
  let some (.install s d _) := js.getLast? | none
  let bs ← pair? d.val
  let some ⟨v, c⟩ := (Elaboration.compileWith 64 (start isa) (Classes.Adapter.hooks (cls isa) 64) js.dropLast).toOption
    | none
  let env := Classes.Adapter.inventory ((cls isa).readNotes c.extension.rules_eq) s.visible
  let some a := orders? s env ps xs sig p | return (none, false)
  let right := a.align 1
  return (some ((right.params 0).val, (right.slots 0).val), (read? v s env ps xs sig p a bs 64).isSome)

example (isa : Bool) : inspect isa file = some (some (1, 1), true) := by cases isa <;> lem_rfl
example (isa : Bool) : inspect isa annotated.val[0] = some (some (1, 0), true) := by cases isa <;> lem_rfl

private theorem rejectedPrefix (isa : Bool) : inspect isa missing.val[0] = some (none, false) := by
  cases isa <;> lem_rfl

private theorem rejectedCall (isa : Bool) : inspect isa swapped.val[0] = some (some (1, 1), false) := by
  cases isa <;> lem_rfl

run_elab do
  for name in [``CrossTarget.Order.Alignment.wrapper_family, ``Orders.forward, ``Orders.call_iff, ``Origin.written_typed,
      ``Origin.denotes_iff, ``Origin.targets_source_iff, ``Origin.unique_expansion, ``Origin.install,
      ``Origin.recorded, ``Origin.exposes, ``Origin.installed_generic, ``targets, ``result_at, ``outcomes,
      ``rejectedPrefix, ``rejectedCall] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
