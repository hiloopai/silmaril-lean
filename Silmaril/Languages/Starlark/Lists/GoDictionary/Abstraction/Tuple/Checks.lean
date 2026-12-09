module

import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Thms
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Defs
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash.Defs

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

deriving instance DecidableEq for Except

private def int (value : Int) : Value := .scalar (.int value)
private def minusZero : Value := .scalar (.float 0x8000000000000000)

private def nest (leaf : Value) (levels : Nat) : Meaning Value :=
  (List.range levels).foldlM (fun value _ => allocateTuple [value]) leaf

private def wideKey (leaf second : Value) : Meaning Value := do
  let deep ← nest leaf 8
  let empty ← allocateTuple []
  allocateTuple [deep, second, empty]

private def buildKeys : Meaning (Value × Value × Value × Value × Value × Value) := do
  let stored ← wideKey (int 0) (.scalar (.bool false))
  let alias ← wideKey minusZero (.scalar (.bool false))
  let collision ← wideKey (int 4294967296) (.scalar (.bool false))
  let distinct ← wideKey (int 0) (int 0)
  let outside ← allocateTuple [stored]
  let outsideAlias ← allocateTuple [alias]
  pure (stored, alias, collision, distinct, outside, outsideAlias)

private def writeBoth (seed : Option TextHash.Seed) (stateAndTable : State × Guards.Table) (item : Value × Value) :
    Option (State × Guards.Table) :=
  let (state, table) := stateAndTable
  match Guards.set state.heap table item.1 item.2 seed, writeDict 0 item.1 item.2 state with
  | .ok () next, .ok () updated => some (updated, next)
  | _, _ => none

private def acceptedFixture : Option Bool := do
  let start : State := { heap := #[⟨.dict [], false⟩] }
  let ((stored, alias, collision, distinct, outside, outsideAlias), state) ←
    match buildKeys start with
    | .ok keys state => some (keys, state)
    | .error .. => none
  let (updated, table) ←
    [(stored, int 7), (collision, int 8), (distinct, int 9), (alias, int 10)].foldlM
      (writeBoth none) (state, ({} : Guards.Table))
  let key ← profile state.heap stored
  let same ← profile state.heap alias
  let clash ← profile state.heap collision
  let entries ← (Comparison.dictionaryEntries updated.heap 0).toOption
  let physical := lookupEntry updated.heap (profile updated.heap) table.rows alias
  let canonical := Comparison.lookupDictionary updated.heap 0 alias
  pure (decide (
    key = same ∧ key.hash = clash.hash ∧ key.code ≠ clash.code ∧
    profile updated.heap stored = some key ∧
    profile (updated.heap.push ⟨.list [int 2], false⟩) stored = some key ∧
    table.rows.keys = [stored, collision, distinct] ∧ entries.map Entry.key = table.rows.keys ∧
    physical.toOption = canonical.toOption ∧
    physical = .ok (some ⟨stored, key.code, int 10⟩) ∧
    Comparison.lookupDictionary updated.heap 0 collision = .ok (some ⟨collision, clash.code, int 8⟩) ∧
    lookupEntry updated.heap (profile updated.heap) table.rows collision = .ok (some ⟨collision, clash.code, int 8⟩) ∧
    profile updated.heap outside = none ∧ profile updated.heap outsideAlias = none ∧
    Comparison.equalAt updated.heap Comparison.defaultDepth outside outsideAlias = .error .comparisonDepth) &&
    (match Guards.set updated.heap { table with activeIterators := 1 } alias (int 11) with
      | .error (.guard .activeIteration) after => decide (after.rows.keys = table.rows.keys)
      | _ => false) &&
    (match Guards.set updated.heap { table with frozen := true } alias (int 11) with
      | .error (.guard .frozen) after => decide (after.rows.keys = table.rows.keys)
      | _ => false))

#guard acceptedFixture = some true

-- A malformed heap cannot smuggle cached tuple codes through admission.
#guard
  let heap : Heap := #[
    ⟨.tuple [int 0] (some [.openTuple, .closeTuple]), false⟩,
    ⟨.tuple [.tuple 1] (some [.openTuple, .closeTuple]), false⟩,
    ⟨.tuple [.tuple 3] (some [.openTuple, .closeTuple]), false⟩]
  decide (profile heap (.tuple 0) = none ∧ profile heap (.tuple 1) = none ∧
    profile heap (.tuple 2) = none ∧ profile heap (.tuple 99) = none)

-- A synthetic observation used only to exercise folding, zero reservation and collisions.
private def zeroFoldSeed : TextHash.Seed :=
  ⟨fun _ => 0x1234567812345678⟩

#guard TextHash.hashText zeroFoldSeed "" == 0x811c9dc5
#guard TextHash.hashText zeroFoldSeed "abcdefghijk" == 0xfa682adb
#guard TextHash.hashText zeroFoldSeed "éééééx" == 0x289ba08b
#guard TextHash.hashText zeroFoldSeed "a\x00b" == 0x10f3abd2
#guard TextHash.hashText zeroFoldSeed "costarring" == 0x5e4daa9d
#guard TextHash.hashText zeroFoldSeed "liquid" == 0x5e4daa9d
#guard TextHash.hashText zeroFoldSeed "éééééé" == 0
#guard TextHash.hashText ⟨fun _ => 0xfedcba9876543210⟩ "éééééé" == 0x88888888

private def textFixture : Option Bool := do
  let seed := some zeroFoldSeed
  let start : State := { heap := #[⟨.dict [], false⟩] }
  let text := Value.string "éééééé"
  let decomposed := Value.string "éééééé"
  let make := do
    let key ← allocateTuple [text, int 0]
    let alias ← allocateTuple [text, minusZero]
    let deep ← nest text 10
    let deepAlias ← nest text 10
    pure (key, alias, deep, deepAlias)
  let ((key, alias, deep, deepAlias), state) ←
    match make start with
    | .ok keys state => some (keys, state)
    | .error .. => none
  let costarring := Value.string "costarring"
  let liquid := Value.string "liquid"
  let filler := (List.range 4).map fun i => int (20 + Int.ofNat i)
  let inserts := [(costarring, int 0), (liquid, int 1), (text, int 2), (key, int 3),
    (decomposed, int 4)] ++ filler.map (fun value => (value, value))
  let (updated, table) ← (inserts ++ [(text, int 5), (alias, int 6)]).foldlM
    (writeBoth seed) (state, ({} : Guards.Table))
  let active := { table with activeIterators := 1 }
  let frozen := { table with frozen := true }
  let lookup (query : Value) := lookupEntry updated.heap (profileWith updated.heap seed) table.rows query seed
  let obs ← profileWith updated.heap seed text
  let aliasObs ← profileWith updated.heap seed alias
  let entries ← (Comparison.dictionaryEntries updated.heap 0).toOption
  let deepTable ← (Deletion.set updated.heap Deletion.Table.empty deep (int 7) seed).toOption
  pure (decide (
    obs.hash = 1 ∧ aliasObs.hash = storedHash (tupleHash [0, scalarHash (.int 0)]) ∧
    profile updated.heap text = none ∧
    table.rows.width.count = 2 ∧ table.rows.keys = [costarring, liquid, text, key, decomposed] ++ filler ∧
    entries.map Entry.key = table.rows.keys ∧
    lookup alias = .ok (some ⟨key, aliasObs.code, int 6⟩) ∧
    lookup alias = (Comparison.lookupDictionary updated.heap 0 alias).mapError Error.runtime ∧
    Deletion.get updated.heap table.rows text seed = .ok (some (int 5)) ∧
    Deletion.get updated.heap table.rows decomposed seed = .ok (some (int 4)) ∧
    Deletion.get updated.heap table.rows costarring seed = .ok (some (int 0)) ∧
    Deletion.get updated.heap table.rows liquid seed = .ok (some (int 1)) ∧
    profileWith updated.heap seed deep = none ∧ profileWith updated.heap seed deepAlias = none ∧
    Deletion.get updated.heap deepTable deepAlias seed = .error (.runtime .comparisonDepth)) &&
    (match Guards.set updated.heap active alias (int 10) seed, Guards.set updated.heap frozen text (int 11) seed with
      | .error (.guard .activeIteration) a, .error (.guard .frozen) b =>
        decide (a.rows.entries = table.rows.entries ∧ b.rows.entries = table.rows.entries)
      | _, _ => false))

#guard textFixture = some true

end Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
