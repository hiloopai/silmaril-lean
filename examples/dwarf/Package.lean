module

import Silmaril.Dwarf.Package.Thms
meta import Silmaril.Dwarf.Package.Defs

open Silmaril.Dwarf Wire Package

example : sectionKind 2 = none := by decide +kernel
example : probe #[⟨4, 1⟩, ⟨8, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] 8 = some 2 := by decide +kernel
example : probe #[⟨4, 1⟩, ⟨0, 0⟩, ⟨8, 2⟩, ⟨0, 0⟩] 8 = none := by decide +kernel

example : probe #[⟨0, 1⟩, ⟨0, 0⟩] 0 = some 1 := by decide +kernel

private def signature (bs : ByteArray) (expectedKind : Nat) : IO Nat := do
  let .ok ((fmt, body), rest) := contribution .little (.ofBytes bs)
    | throw (IO.userError "bad DWO")
  let .ok (version, c) := uint .little 2 body | throw (IO.userError "missing version")
  let .ok (kind, c) := uint .little 1 c | throw (IO.userError "missing kind")
  unless rest.remaining == 0 && version == 5 && kind == expectedKind do
    throw (IO.userError "expected one split unit of requested kind")
  let .ok (_, c) := take (1 + fmt.offsetSize) c | throw (IO.userError "short header")
  let .ok (id, _) := uint .little 8 c | throw (IO.userError "missing ID")
  return id

public def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw (IO.userError "expected fixture directory and index kind")
  let (files, kind) ← match mode with
    | "cu" => pure (["a", "b"], 5)
    | "tu" => pure (["t"], 6)
    | _ => throw (IO.userError "expected cu or tu")
  let index ← IO.FS.readBinFile (dir ++ "/index")
  let .ok (es, rest) := (readIndex .little).run (.ofBytes index)
    | throw (IO.userError "bad package index")
  unless rest.remaining == 0 do throw (IO.userError "trailing data")
  let info ← IO.FS.readBinFile (dir ++ "/pkg.info")
  let abbrevs ← IO.FS.readBinFile (dir ++ "/pkg.abbrev")
  let sections : Section → Option ByteArray := fun
    | .info => some info
    | .abbrev => some abbrevs
    | _ => none
  for file in files do
    let input ← IO.FS.readBinFile (dir ++ "/" ++ file ++ ".info")
    let table ← IO.FS.readBinFile (dir ++ "/" ++ file ++ ".abbrev")
    let sig ← signature input kind
    for (s, expected) in [(Section.info, input), (.abbrev, table)] do
      let .ok true := matchesBytes sections es sig s expected.data.toList
        | throw (IO.userError "DWP selection disagrees with original DWO")
      if (select (fun _ => none) es sig s).isOk then
        throw (IO.userError "accepted missing backing section")
      if (select sections (es ++ es) sig s).isOk then
        throw (IO.userError "accepted duplicate cell")
      let .ok false := matchesBytes sections es sig s (0 :: expected.data.toList)
        | throw (IO.userError "incorrectly accepted mutation")
  IO.println s!"Checked info and abbreviations of {files.length} units ({mode}) in {es.length} cells"
