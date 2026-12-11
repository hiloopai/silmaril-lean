module

import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Thms
meta import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Schema.ClusteredSecondary

-- NULL precedes even a negative integer. No SQL predicate or coercion.
example (n : Int) (a b c d : Integrity.Scalar) :
    ([⊥, a, b] : Integrity.Key) < [(n : Integrity.Scalar), c, d] := by
  simp [List.cons_lt_cons_iff]

private def check (dir : System.FilePath) (name : String) : IO Unit := do
  let file : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
  let read := Integrity.WholeImage.read file ⟨16, 3, 8192, 1⟩
  let err := IO.userError s!"secondary order control: {name}"
  if name == "absent-page" then
    let .error _ := read | throw err
    return
  let s ← IO.ofExcept (read.mapError reprStr)
  let b ← IO.ofExcept ((Schema.ClusteredSecondary.bind s).mapError reprStr)
  let order := b.ordered?
  let corr := b.corresponds?
  if name == "primary" then
    unless order == some true && corr.isNone && b.owner.rows?.isNone do throw err
    return
  let some rows := b.owner.rows? | throw err
  if name == "width" || name == "decode" then
    unless order.isNone && corr.isNone && b.tuples?.isNone do throw err
    return
  let some tuples := b.tuples? | throw err
  if name == "blob" then
    unless order.isNone && b.orderKeys?.isNone && corr == some false do throw err
    return
  let some keys := b.orderKeys? | throw err
  let sorted := b.sortedProjection rows
  let unique := decide (Schema.Clustered.UniqueKeys rows)
  unless keys.length == b.secondary.tree.assembly.entries.length &&
      order == some (decide (keys.Pairwise (· < ·))) do throw err
  match name with
  | "stale" =>
    unless unique && order == some true && corr == some false && tuples != sorted do throw err
  | "shared-pk" | "equal" =>
    unless !unique && corr == some true && tuples == sorted &&
        order == some (name == "shared-pk") do throw err
  | _ =>
    let clean := ["ab", "va", "interior"].contains name
    unless unique && corr == some true && order == some clean && (tuples == sorted) == clean do
      throw err
    if name == "suffix" then
      unless tuples.map (List.take 2) == sorted.map (List.take 2) do throw err
    if name == "interior-swap" then
      -- Secondary interior entries at zero-based ordinals 38 and 76.
      unless tuples.length == 120 && tuples == (sorted.set 38 sorted[76]!).set 76 sorted[38]! do
        throw err

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected scratch directory")
  for name in ["ab", "va", "interior", "reverse", "suffix", "interior-swap",
      "stale", "shared-pk", "equal", "primary", "width", "decode", "blob", "absent-page"] do
    check (System.FilePath.mk folder) name
  IO.println "secondary order, sorted projection, interior and independent stop controls passed"
