module

import Silmaril.Crypto.SHA256.Defs
import Silmaril.Elf.Staged.Partition.Defs
import Silmaril.Formats.Category.Parser.Partition.Thms
import Silmaril.Formats.Email.Partition.Defs

open Silmaril Silmaril.Formats Silmaril.Formats.ParseTree

namespace SilmarilParse

def usage : String :=
  "Usage: silmaril-parse --format auto|elf|email --json FILE\n       silmaril-parse --help"

def digestHex (bytes : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList ((Silmaril.Crypto.SHA256.digest bytes.toList).flatMap fun b =>
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def exportChecked {Tag A : Type} (wire : Bytes) (path format : String)
    (render : Tag → TagInfo) (fallback : Tag)
    (decode : Bytes → Option (PartitionedParser.Packed Tag × A)) (details : A → Details) : Option Lean.Json :=
  match h : PartitionedParser.checked decode wire with
  | none => none
  | some ast =>
    let parser := PartitionedParser.ofDecoder decode fallback
    have ok : parser.parser.obj.rel wire ast := h
    some (exportTree render format path wire (parser.parsedTree ok) (details ast.2) (some (digestHex wire)))

def detect (wire : Bytes) (path : String) : Option String :=
  if wire.toList.take 4 == [127, 69, 76, 70] then some "elf"
  else if path.toLower.endsWith ".eml" || Email.Partition.hasHeaderPrefix wire then some "email"
  else none

def run (format path : String) : IO UInt32 := do
  let wire : Bytes := ⟨← IO.FS.readBinFile path⟩
  let selected := if format == "auto" then detect wire path else some format
  let json := match selected with
    | some "elf" => exportChecked wire path "elf" Elf.Staged.Partition.ElfTag.info
        Elf.Staged.Partition.rootTag Elf.Staged.Partition.decode Prod.snd
    | some "email" => exportChecked wire path "email" Email.Partition.EmailTag.info
        Email.Partition.rootTag Email.Partition.decode id
    | _ => none
  match json with
  | some output => IO.println output.compress; return 0
  | none =>
    IO.eprintln (s!"silmaril-parse: {path}: " ++
      (selected.map (· ++ " parser rejected the input") |>.getD "could not detect ELF or Email"))
    return 1

end SilmarilParse

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] => IO.println SilmarilParse.usage; return 0
  | ["--format", format, "--json", path] =>
    if ["auto", "elf", "email"].contains format then
      try SilmarilParse.run format path catch e =>
        IO.eprintln s!"silmaril-parse: {e}"
        return 1
    else IO.eprintln SilmarilParse.usage; return 2
  | _ => IO.eprintln SilmarilParse.usage; return 2
