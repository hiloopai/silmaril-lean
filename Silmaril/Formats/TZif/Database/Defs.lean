module

public import Silmaril.Formats.TZif.Defs
public import Silmaril.Numeric.TimeZone.Named.Defs
import Std.Data.HashMap.Basic

/-! # Bounded TZif zones and IANA Link records -/

public section

namespace Silmaril.Formats.TZif

open Numeric.Timestamp Numeric.TimeZone

/-- Use exactly the explicit rows and support of `toSchedule?`. -/
@[expose] def Block.toNamedZone? (block : Block) (name : String)
    (start stop : Ticks .utcInstant .second) : Option NamedZone := do
  let (initial, rows) ← block.explicitRows? start.ticks stop.ticks
  NamedZone.ofTransitions? name start stop initial.offsetSeconds
    (rows.map fun row => ⟨⟨row.second⟩, row.localType.offsetSeconds⟩)

/-- A validated lookup table with direct aliases and the original TZif footer bytes. -/
structure Database where
  private mk ::
  private zones : Std.HashMap String (NamedZone × List UInt8)
  private aliases : Std.HashMap String String

namespace Database

structure Link where
  target : String
  name : String
  deriving DecidableEq, Repr

inductive Error where
  | tzif (name : String) (error : TZif.Error)
  | unsupportedInterval (name : String)
  | invalidName (name : String)
  | duplicateName (name : String)
  | missingTarget (name target : String)
  | linkSizeLimit
  | linkSyntax (line : Nat)
  deriving DecidableEq, Repr

private def validName (name : String) : Bool :=
  (name.splitOn "/").all fun component =>
    !component.isEmpty && component != "." && component != ".." &&
    component.toList.all fun c => c.isAlphanum || c == '_' || c == '+' || c == '-' || c == '.'

private def parseLink (line : String) (number : Nat) : Except Error (Option Link) :=
  let record := String.ofList (line.toList.takeWhile (· != '#'))
  match (record.splitToList (fun c => c == ' ' || c == '\t')).filter (! ·.isEmpty) with
  | [] => .ok none
  | ["Link", target, name] =>
    if validName target && validName name then .ok (some ⟨target, name⟩)
    else .error (.linkSyntax number)
  | _ => .error (.linkSyntax number)

/-- Parse full-spelling IANA `Link TARGET LINK-NAME` records, with LF, spaces,
    tabs, and hash comments. The budget counts UTF-8 bytes of the source. -/
def parseLinks (maxBytes : Nat) (source : String) : Except Error (List Link) := do
  if maxBytes < source.utf8ByteSize then throw .linkSizeLimit
  let records ← ((source.splitOn "\n").zipIdx 1).mapM fun (line, number) => parseLink line number
  return records.filterMap id

/-- Build all zones on one half-open UTC interval, with a byte budget per
    TZif payload and another for the links. Every alias must target a loaded zone. -/
def load (maxZoneBytes maxLinkBytes : Nat) (start stop : Ticks .utcInstant .second)
    (files : List (String × Bytes)) (source : String) : Except Error Database := do
  let links ← parseLinks maxLinkBytes source
  let mut zones : Std.HashMap String (NamedZone × List UInt8) := {}
  for (name, bytes) in files do
    if !validName name then throw (.invalidName name)
    if zones.contains name then throw (.duplicateName name)
    let block ← (parse maxZoneBytes bytes).mapError (.tzif name)
    let some zone := block.toNamedZone? name start stop | throw (.unsupportedInterval name)
    zones := zones.insert name (zone, block.footer)
  let mut aliases : Std.HashMap String String := {}
  for link in links do
    if zones.contains link.name || aliases.contains link.name then throw (.duplicateName link.name)
    if !zones.contains link.target then throw (.missingTarget link.name link.target)
    aliases := aliases.insert link.name link.target
  return ⟨zones, aliases⟩

/-- Look up an opaque, case-sensitive key. `inl` is a checked zone, `inr` is
    an alias target, and `none` means the key is absent. -/
def entry (db : Database) (name : String) : Option (NamedZone ⊕ String) :=
  match db.zones[name]? with
  | some (zone, _) => some (.inl zone)
  | none => db.aliases[name]?.map Sum.inr

/-- Return exact footer octets (without the framing newlines) for a zone key. -/
def footer? (db : Database) (name : String) : Option (List UInt8) :=
  db.zones[name]?.map Prod.snd

end Database

end Silmaril.Formats.TZif
