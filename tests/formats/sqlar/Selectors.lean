module

public meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
public meta import Silmaril.Formats.Sqlite.Sqlar.Native.Image

open Silmaril.Formats.Sqlite.Sqlar

-- Read all five fields in name order before and after the stock shell's deletion.
private meta def rows (bytes : ByteArray) : IO (List Row) := do
  let some archive := Native.read? ⟨bytes⟩ | throw (IO.userError "unreadable selector fixture")
  return archive.map Member.row

/-- The caller supplies the hash-checked SQLite shell from reference.sh. -/
public meta def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected pinned SQLite shell")
  let exe ← IO.FS.realPath sqlite
  IO.FS.withTempDir fun dir => do
    let ar := fun (command : String) =>
      IO.Process.run { cmd := exe.toString, args := #["test.db", ".ar " ++ command], cwd := some dir }
    IO.FS.createDir (dir / "cafe")
    IO.FS.createDir (dir / "café")
    IO.FS.writeFile (dir / "cafe/é") "A"
    IO.FS.writeFile (dir / "café/leaf") "B"
    IO.FS.writeFile (dir / "café2") "C"
    discard <| ar "-c cafe café café2"
    let path := dir / "test.db"
    let original ← IO.FS.readBinFile path
    let all ← rows original
    unless all.map Row.name == ["cafe", "cafe/é", "café", "café/leaf", "café2"] do
      throw (IO.userError "unexpected selector fixture")

    -- Prospective literal subtree semantics. No glob or normalization policy is implied.
    let subtree := all.filter fun r => r.name == "café" || r.name.startsWith "café/"
    unless subtree.map Row.name == ["café", "café/leaf"] do
      throw (IO.userError "literal subtree mismatch")

    let cases : List (String × String × Bool × List String) :=
      [("cafe", "cafe", false, ["cafe", "cafe/é"]),
       ("café", "café", false, ["café"]),
       ("café/", "café", false, ["café"]),
       ("café/leaf", "café/leaf", false, ["café/leaf"]),
       ("caf?", "caf?", true, ["cafe", "cafe/é", "café", "café/leaf"]),
       ("café/*", "café/*", true, ["café/leaf"])]
    for (arg, normalized, glob, names) in cases do
      IO.FS.writeBinFile path original
      let flags := (if glob then "g " else " ") ++ arg
      let q : Request := ⟨.list, true, [normalized], glob, false, false⟩
      let o : Logical.Observations := { archive := all }
      let chosen := all.filter fun r => names.contains r.name
      let kept := all.filter fun r => !names.contains r.name
      -- Stock listing has no ORDER BY. These fixture names contain no newlines.
      let listed := ((← ar ("-t" ++ flags)).splitOn "\n").filter (· != "")
      unless listed.mergeSort (· ≤ ·) == names &&
          Logical.check Logical.supported q o (.ok (.listed chosen)) do
        throw (IO.userError s!"listing mismatch for {arg}")
      discard <| ar ("-r" ++ flags)
      let remaining ← rows (← IO.FS.readBinFile path)
      unless remaining == kept && Logical.check Logical.supported { q with op := .remove } o
          (.ok (.removed chosen remaining)) do
        throw (IO.userError s!"removal mismatch for {arg}")
    IO.println "SQLAR pinned shell selector checks passed"
