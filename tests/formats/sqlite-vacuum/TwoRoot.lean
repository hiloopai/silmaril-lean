module
import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Prepare
meta import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Prepare

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum.TwoRoot

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩

private def field : Value → String
  | .integer n => toString n
  | .null => "NULL"
  | _ => "unexpected"

private def render (xs : List (List Value)) : String :=
  String.join (xs.map fun row => String.intercalate "|" (row.map field) ++ "\n")

private def compareRows {file : Bytes} {side : Side} (v : Certificate file limits side)
    (dir : System.FilePath) (interior : Nat) : IO Unit := do
  let b := v.binding
  for a in [b.owner.primary.tree.assembly, b.secondary.tree.assembly] do
    let pages := a.tree.pagesEvidence.filter (·.kind.isInterior)
    unless a.entries.length == 480 && (pages.map (·.cells.length)).sum == interior do
      throw (IO.userError "interior record count")
  let some actual := b.tuples? | throw (IO.userError "secondary projection")
  unless render (v.rows.map (·.declared)) == (← IO.FS.readFile (dir / "primary")) &&
      render actual == (← IO.FS.readFile (dir / "secondary")) do throw (IO.userError "SQL reads")

public def main (args : List String) : IO Unit := do
  let [folder, phase] := args | throw (IO.userError "expected scratch folder and phase")
  let dir := System.FilePath.mk folder
  let read := fun (name : String) => Bytes.mk <$> IO.FS.readBinFile (dir / name)
  let src ← read "source"
  if phase == "prepare" then
    let c ← IO.ofExcept ((prepare src limits none).mapError reprStr)
    IO.FS.writeBinFile (dir / "native") c.bytes.data
    return
  let v ← IO.ofExcept ((certify src limits .source).mapError reprStr)
  let .error (.stopped (.declaration .catalog)) := Vacuum.Clustered.verify src limits
    | throw (IO.userError "singleton accepted two roots")
  compareRows v dir 11
  for (name, n) in [("stock", 10), ("native", 11)] do
    let r ← IO.ofExcept ((replay v (← read name) none).mapError reprStr)
    compareRows r.after dir n

  -- The two failures are independent even on the same physical profile.
  for (name, ordered) in [("swap", false), ("stale", true)] do
    let s ← IO.ofExcept ((Integrity.WholeImage.read (← read name) limits).mapError reprStr)
    let b ← IO.ofExcept ((Schema.ClusteredSecondary.bind s).mapError reprStr)
    unless b.ordered? == some ordered && b.corresponds? == some (!ordered) do
      throw (IO.userError name)
  let .error .secondaryOrder := replay v (← read "swap") none | throw (IO.userError "tie")
  let .error .correspondence := replay v (← read "stale") none | throw (IO.userError "stale")
  let .error .secondaryProjection := replay v (← read "class") none | throw (IO.userError "type")
  let clean ← read "clean"
  let .ok _ := certify clean limits .target | throw (IO.userError "clean edit")
  let .error .preservation := replay v clean none | throw (IO.userError "changed records")
  let .error .profile := replay v (← read "roles") none | throw (IO.userError "roles")
  let .error .catalog := replay v (← read "key") none | throw (IO.userError "catalog key")
  let .error (.physical (.pointerMap _)) := replay v (← read "parent") none
    | throw (IO.userError "parent")
  let .error .transition := replay v (← read "counter") none | throw (IO.userError "counter")
  let .error (.input (.primaryIssues _)) := prepare (← read "primary-order") limits none
    | throw (IO.userError "primary order")
  let .error (.input .into) := prepare src limits (some "dst") | throw (IO.userError "INTO")
  IO.println "two-root replay, primary and secondary order, correspondence and preservation passed"
