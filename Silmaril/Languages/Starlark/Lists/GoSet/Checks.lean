module

public import Silmaril.Languages.Starlark.Lists.GoSet.Defs
meta import Silmaril.Languages.Starlark.Lists.GoSet.Defs

namespace Silmaril.Languages.Starlark.Lists.GoSet

open GoDictionary

private def int (n : Int) : Value := .scalar (.int n)
private def oneFloat : Value := .scalar (.float 0x3ff0000000000000)
private def minusZero : Value := .scalar (.float 0x8000000000000000)
private def flag : Value := .scalar (.bool true)
private def seed : TextHash.Seed := ⟨fun _ => 0⟩ -- only short strings are used

public def fixtureHeap : Heap := #[
  ⟨.tuple [flag] none, false⟩,
  ⟨.tuple [.string "雪", .tuple 0] none, false⟩,
  ⟨.tuple [.string "雪", .tuple 0] none, false⟩]

public def orderSnapshots : Except GoDictionary.Error (List (String × List Value)) := do
  let initial ← [oneFloat, .tuple 1, minusZero, int 1, int 0, .tuple 2].foldlM
    (fun storage item => insert fixtureHeap storage item (some seed)) empty
  let (_, removed) ← erase fixtureHeap initial (int 1) (some seed)
  let (_, absent) ← erase fixtureHeap removed (int 1) (some seed)
  let restored ← insert fixtureHeap absent (int 1) (some seed)
  let grown ← (List.range 12).reverse.foldlM (fun s n => insert #[] s (int (Int.ofNat n))) empty
  return [("empty", empty.elements), ("initial", initial.elements), ("removed", removed.elements),
    ("absent", absent.elements), ("restored", restored.elements), ("grown", grown.elements)]

#guard orderSnapshots.toOption == some
  [("empty", []), ("initial", [oneFloat, .tuple 1, minusZero]), ("removed", [.tuple 1, minusZero]),
   ("absent", [.tuple 1, minusZero]), ("restored", [.tuple 1, minusZero, int 1]),
   ("grown", (List.range 12).reverse.map (fun n => int (Int.ofNat n)))]

#guard (do
  let full ← (List.range 8).foldlM (fun storage n => insert #[] storage (int (Int.ofNat n))) empty
  let duplicate ← insert #[] full oneFloat
  let grown ← insert #[] duplicate (int 8)
  let (found, removed) ← erase #[] grown oneFloat
  let (absent, same) ← erase #[] removed oneFloat
  let restored ← insert #[] same oneFloat
  pure (decide (duplicate.table.width = .one) && decide (grown.table.width = .two) && found && !absent &&
    restored.elements == ((List.range 9).filter (· != 1)).map (fun n => int (Int.ofNat n)) ++ [oneFloat])
  : Except GoDictionary.Error Bool).toOption == some true

#guard let state : State := { heap := fixtureHeap, iterators := [91], bindings := fun _ => some (int 7) }
  match insertAt empty (.tuple 1) (some seed) state, eraseAt empty (.list 0) none state with
  | .ok next reached, .error (.unsupportedKey (.list 0)) failed =>
    next.elements == [.tuple 1] && reached.heap == state.heap && failed.heap == state.heap &&
      reached.iterators == [91] && failed.iterators == [91]
  | _, _ => false

-- Distinct, deep equal tuples reach the comparison limit; no insertion
-- rule turns that error into either a duplicate or a fresh member.
private def tower (offset : Nat) : List Cell := (List.range 13).map fun n =>
  ⟨.tuple [if n = 0 then int 7 else .tuple (offset + n - 1)] none, false⟩

#guard let heap : Heap := (tower 0 ++ tower 13).toArray
  match insert heap empty (.tuple 12) with
  | .ok once => match insert heap once (.tuple 25) with
    | .error (.runtime .comparisonDepth) => once.elements == [.tuple 12]
    | _ => false
  | _ => false

end Silmaril.Languages.Starlark.Lists.GoSet
