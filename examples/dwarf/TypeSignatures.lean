module

import Silmaril.Dwarf.Types.Signatures.Thms
meta import Silmaril.Dwarf.Types.Signatures.Defs

/-! Compare linked GCC type units with independently generated streams and MD5 digests. -/

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

private def requireOk {α : Type} (x : Result α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

private def load (dir : System.FilePath) : IO Context := do
  let mut files := []
  for k in [Wire.Section.info, .abbrev, .str, .types] do
    let path := dir / k.name
    if ← path.pathExists then files := (k, ← IO.FS.readBinFile path) :: files
  let sections := fun k => files.lookup k
  let us ← requireOk (Info.decode .gnuFlags .little sections 0 .info)
  let tus ← if (sections .types).isSome then
      requireOk (Info.decode .gnuFlags .little sections 0 .types) else pure []
  return ⟨⟨{ units := us ++ tus }, fun _ => sections, .little⟩, .gnuFlags, true⟩

private def oracle (dir : System.FilePath) (c : Context) (t : Info.Target) : IO String := do
  let bytes ← requireOk (c.info.name t)
  let some name := String.fromUTF8? ⟨bytes.toArray⟩ | throw (IO.userError "invalid name")
  unless ["Item", "Root", "Node"].contains name do throw (IO.userError "unknown type")
  let stream ← requireOk (c.flatten t)
  unless stream == (← IO.FS.readBinFile (dir / (name ++ ".flat"))).data.toList do
    throw (IO.userError s!"{name} stream mismatch")
  unless MD5.digest stream == (← IO.FS.readBinFile (dir / (name ++ ".md5"))).data.toList do
    throw (IO.userError s!"{name} MD5 mismatch")
  return name

private def pair (dir : System.FilePath) (c : Context) : IO Unit := do
  let targets ← requireOk c.verifyCatalog
  let names ← targets.mapM (oracle dir c)
  unless names.length == 2 && names.contains "Item" && names.contains "Root" do
    throw (IO.userError "expected two checked primaries")
  let [stub] := c.typeUnits.flatMap fun u =>
    (u.entries.filter (fun d => (d.attribute 0x69).isSome)).map (Info.Target.mk u)
    | throw (IO.userError "expected one GCC proxy")
  let src := stub.owner.header.id
  let ref := Info.Reference.unitRelative (stub.die.pos - src.start)
  let item ← requireOk (c.verifyLink src ref)
  unless (← requireOk (c.info.name item)) == "Item".toUTF8.data.toList do
    throw (IO.userError "wrong proxy destination")
  let strict := { c with gccProxies := false }
  if (strict.resolveType src ref).isOk then throw (IO.userError "proxy in strict mode")
  let dup := { c with info.catalog.units := item.owner :: c.info.catalog.units }
  if (dup.verifyLink src ref).isOk then throw (IO.userError "ambiguous signature")
  IO.println "verified both primaries and the declaration link"

private def bits (dir : System.FilePath) (c : Context) : IO Unit := do
  let [u] := c.typeUnits | throw (IO.userError "expected one type unit")
  let some (sig, _) := u.header.kind.primary | throw (IO.userError "missing signature")
  let t ← requireOk (c.info.catalog.resolve u.header.id (.signature sig))
  unless (← oracle dir c t) == "Node" do throw (IO.userError "wrong bit-field fixture")
  if u.header.version == .v5 && sig == 0x19803581cc706365 then
    let .error (.mismatch "type signature") := c.verifyCatalog
      | throw (IO.userError "accepted a digest omitting the data bit offsets")
    IO.println "rejected the producer digest omitting data bit offsets"
  else
    let _ ← requireOk (c.verifyLink u.header.id (.signature sig))
    IO.println "verified the bit-field signature"

public def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw (IO.userError "expected directory and fixture mode")
  let c ← load dir
  match mode with
  | "pair" => pair dir c
  | "bits" => bits dir c
  | _ => throw (IO.userError "unknown mode")
