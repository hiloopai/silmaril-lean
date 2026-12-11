module
import Silmaril.Formats.Sqlite.Vacuum.Logical.Thms
meta import Silmaril.Formats.Sqlite.Vacuum.Logical.Thms

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum Vacuum.Logical

private def render (t : Table) : String :=
  String.join ((List.finRange t.count).map fun i =>
    String.intercalate "|" ((List.range t.schema.columns.length).map fun j =>
      match t.cell i j with
      | none => "undefined"
      | some none => "NULL"
      | some (some n) => toString n) ++ "\n")

private def ids (t : Table) := (List.finRange t.count).map t.rowid

public def main (args : List String) : IO Unit := do
  let [folder, mode] := args | throw (IO.userError "expected folder and profile")
  let dir := System.FilePath.mk folder
  let read := fun (name : String) => Bytes.mk <$> IO.FS.readBinFile (dir / name)
  match mode with
  | "cluster" =>
    let v ← IO.ofExcept ((TwoRoot.certify (← read "source") ⟨64, 4, 1024, 4⟩ .source).mapError reprStr)
    let r ← IO.ofExcept ((TwoRoot.replay v (← read "stock") none).mapError reprStr)
    let pair := checkedCluster r
    let expected ← IO.FS.readFile (dir / "primary")
    for t in [pair.before, pair.after] do
      unless t.count == 480 && render t == expected do throw (IO.userError "cluster projection")
  | "dense" =>
    let v ← IO.ofExcept ((ResolvedPlan.verify (← read "duplicates") []).mapError reprStr)
    let r ← IO.ofExcept ((DenseRowid.replay v (← read "duplicates-stock") [] none).mapError reprStr)
    let some pair := checkedDense? r | throw (IO.userError "undefined dense read")
    for t in [pair.before, pair.after] do
      unless render t == "7\n7\nNULL\n" do throw (IO.userError "dense projection")
    unless ids pair.before == [some (-9), some 0, some 17] &&
        ids pair.after == [some 1, some 2, some 3] do throw (IO.userError "dense ids")
  | _ => throw (IO.userError "unknown profile")
  IO.println s!"logical {mode} fixture passed"
