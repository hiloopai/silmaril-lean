module

import Silmaril.Machine.SQLite.Spatial.RTree.Thms
import Mathlib.Algebra.Order.Group.Int
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.SQLite.Spatial.RTree

private def interval (lo hi : Int) (ordered : lo ≤ hi) : Box (Fin 1) Int :=
  ⟨fun _ => lo, fun _ => hi, fun _ => ordered⟩

private def exactRow := Box.point (fun _ : Fin 1 => (16777217 : Int))
private def storedRow := interval 16777216 16777218 (by decide)
private def lowerContact := Box.point (fun _ : Fin 1 => (16777216 : Int))

private def singleton (row : Box (Fin 1) Int) : Store Int64 (Fin 1) Int :=
  (∅ : Store Int64 (Fin 1) Int).insert 1 row

private theorem singleton_query (row : Box (Fin 1) Int) (q : Query (Fin 1) Int) :
    (singleton row).query q 1 ↔ q.SqlMatches row := by
  simp [Store.query, Store.results, singleton]

-- The widening can introduce an overlap at the lower stored boundary.
example : (singleton storedRow).query (.overlap lowerContact) 1 ∧
    ¬ (singleton exactRow).query (.overlap lowerContact) 1 := by
  rw [singleton_query, singleton_query]
  unfold Query.SqlMatches
  decide

-- The same widening can miss an exact row on the contained-within boundary.
example : (singleton exactRow).query (.containedWithin exactRow) 1 ∧
    ¬ (singleton storedRow).query (.containedWithin exactRow) 1 := by
  rw [singleton_query, singleton_query]
  unfold Query.SqlMatches
  decide

example (q : Query (Fin 1) Int) : ¬ (singleton storedRow).query q 2 := by
  simp [Store.query, Store.results, singleton]

private theorem error : exactRow.EndpointError storedRow (fun _ => 1) (fun _ => 1) := by
  unfold Box.EndpointError
  decide

-- A gap of one is bridged. A gap of two still separates the stored box.
example : ¬ storedRow.Overlaps (Box.point (fun _ => 16777215)) :=
  error.not_overlaps_of_gap ⟨0, Or.inl (by decide)⟩

-- A one-unit margin on each side is sufficient, including equality.
example : storedRow.Contains storedRow :=
  error.contains_of_margin (by decide)

private def square (lo hi : Int) (h : lo ≤ hi) : Box (Fin 2) Int :=
  ⟨fun _ => lo, fun _ => hi, fun _ => h⟩

example : (square 0 1 (by decide)).Overlaps (square 1 2 (by decide)) :=
  ⟨fun _ => 1, by unfold Box.HasPoint; decide, by unfold Box.HasPoint; decide⟩

example : (square 0 1 (by decide)).Separated (square 2 3 (by decide)) :=
  ⟨1, Or.inl (by decide)⟩

example : ∃ out, I32.encode (interval (-2147483648) 2147483647 (by decide)) = some out :=
  I32.encode_iff.mpr (by decide)

example : (I32.encode (interval 2147483647 2147483648 (by decide))).isNone := by decide
example : (I32.encode (interval (-2147483649) (-2147483648) (by decide))).isNone := by decide

end Silmaril.Machine.SQLite.Spatial.RTree

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Machine.SQLite.Spatial.RTree).isPrefixOf owner ||
        (`Silmaril.Proofs.Machine.SQLite.Spatial.RTree).isPrefixOf owner do
      continue
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
      seen := seen.insert axiomName
    checked := checked + 1
  if checked == 0 then throwError "No R*Tree declarations audited"
  logInfo m!"Audited {checked} R*Tree declarations for transitive axioms: {seen.toList}"
