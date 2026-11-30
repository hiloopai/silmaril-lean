module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.TZif.Database.Thms
meta import Silmaril.Data.IncludeBytes.Types
meta import Silmaril.Formats.TZif.Database.Defs
meta import Silmaril.Numeric.Timestamp.Defs
meta import Silmaril.Numeric.TimeZone.Named.Defs

open Silmaril.Formats Silmaril.Formats.TZif
open Silmaril.Numeric.Timestamp Silmaril.Numeric.TimeZone

private def name := "America/New_York"
private def aliasName := "US/Eastern"
private def zoneFile : Bytes := ⟨include_bytes "New_York.tzif"⟩
private def links : String := include_str "backward.links"
private def files := [(name, zoneFile)]
private def start : Ticks .utcInstant .second := ⟨1704067200⟩
private def stop : Ticks .utcInstant .second := ⟨1735689600⟩

private def fixture := Database.load 194 128 start stop files links

private def zoneCheck (check : NamedZone → Bool) : Bool :=
  match fixture with
  | .error _ => false
  | .ok db =>
    match db.entry aliasName with
    | some (.inr target) =>
      match db.entry target with
      | some (.inl zone) => target == name && check zone
      | _ => false
    | _ => false

#guard match fixture with
  | .error _ => false
  | .ok db =>
    (db.entry "america/New_York").isNone && (db.entry "US/eastern").isNone &&
    (db.entry "Europe/Paris").isNone &&
    db.footer? name == some "EST5EDT,M3.2.0,M11.1.0".toUTF8.data.toList

#guard zoneCheck fun zone =>
  zone.name == name && zone.initialOffsetSeconds == -18000 &&
  zone.transitions.map (fun row => (row.instant.ticks, row.offsetAfterSeconds)) ==
    [(1710054000, -14400), (1730613600, -18000)]

#guard zoneCheck fun zone =>
  decide (zone.resolveLocal (⟨1710037800⟩ : Ticks .localReading .second) = .noSolution)

#guard zoneCheck fun zone =>
  let first : Ticks .utcInstant .second := ⟨1730611800⟩
  let second : Ticks .utcInstant .second := ⟨1730615400⟩
  decide (zone.resolveLocal (⟨1730597400⟩ : Ticks .localReading .second) =
    .ambiguous first.denote second.denote [])

#guard zoneCheck fun zone =>
  (zone.toLocal? (⟨1704067199⟩ : Ticks .utcInstant .second)).isNone &&
  (zone.toLocal? start).isSome && (zone.toLocal? stop).isNone

#guard Database.parseLinks 128 ("# comment\n\n" ++ links ++ " \t# end\n") =
  .ok [⟨name, aliasName⟩]
#guard Database.parseLinks 128 "# comment\nRule US 2007 max - Mar Sun>=8 2:00 1:00 D" =
  .error (.linkSyntax 2)
#guard Database.parseLinks 128 "Link America/New_York" = .error (.linkSyntax 1)
#guard Database.parseLinks 128 "Link America/New_York US/Eastern extra" = .error (.linkSyntax 1)
#guard Database.parseLinks 128 "Link America/New_York US/../Eastern" = .error (.linkSyntax 1)
#guard Database.parseLinks 2 "#é" = .error .linkSizeLimit

private def loadError (result : Except Database.Error Database) : Option Database.Error :=
  match result with
  | .error error => some error
  | .ok _ => none

#guard loadError (Database.load 194 128 start stop files (links ++ links)) =
  some (.duplicateName aliasName)
#guard loadError (Database.load 194 128 start stop files "Link America/New_York America/New_York") =
  some (.duplicateName name)
#guard loadError (Database.load 194 128 start stop files (links ++ "Link US/Eastern US/Test")) =
  some (.missingTarget "US/Test" aliasName)

#guard (Database.load 194 128 start ⟨1762063200⟩ files links).isOk
#guard loadError (Database.load 194 128 start ⟨1762063201⟩ files links) =
  some (.unsupportedInterval name)
#guard loadError (Database.load 194 128 ⟨1704067199⟩ stop files links) =
  some (.unsupportedInterval name)
#guard loadError (Database.load 193 128 start stop files links) = some (.tzif name .sizeLimit)
#guard loadError (Database.load 194 128 start stop [(name, ⟨zoneFile.data.set! 4 0x34⟩)] links) =
  some (.tzif name .version)
#guard loadError (Database.load 194 128 start stop [(name, ⟨zoneFile.data.set! 193 0⟩)] links) =
  some (.tzif name .footer)

private def acceptsStop (seconds : Int) : Bool :=
  match parse 194 zoneFile with
  | .ok block => (block.toNamedZone? name start ⟨seconds⟩).isSome
  | .error _ => false

example : acceptsStop 1762063200 = true ∧ acceptsStop 1762063201 = false := by decide +kernel

#print axioms Database.namedZone_schedule
