module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.TZif.LocalTypes.Defs
import Silmaril.Numeric.TimeZone.Policy.Thms

open Silmaril.Formats Silmaril.Formats.TZif
open Silmaril.Numeric.TimeZone Silmaril.Numeric.Timestamp

private def start2025 : Ticks .utcInstant .second := ⟨1735689600⟩
private def stop2025 : Ticks .utcInstant .second := ⟨1767225600⟩
private def dublin1968Start : Ticks .utcInstant .second := ⟨-37324800⟩
private def dublin1968Stop : Ticks .utcInstant .second := ⟨-37152000⟩
private def dublin1968Cut : Int := -37242000
private def dublinAdvance : Int := 1743296400
private def dublinRollback : Int := 1761440400
private def lordHoweRollback : Int := 1743865200
private def lordHoweAdvance : Int := 1759591800

private def dublin2025 := PolicySchedule.ofChanges? "Europe/Dublin" start2025 stop2025
  ⟨3600, -3600⟩ [⟨⟨dublinAdvance⟩, ⟨3600, 0⟩⟩, ⟨⟨dublinRollback⟩, ⟨3600, -3600⟩⟩]

private def lordHowe2025 := PolicySchedule.ofChanges? "Australia/Lord_Howe" start2025 stop2025
  ⟨37800, 1800⟩ [⟨⟨lordHoweRollback⟩, ⟨37800, 0⟩⟩, ⟨⟨lordHoweAdvance⟩, ⟨37800, 1800⟩⟩]

private def dublin1968 := PolicySchedule.ofChanges? "Europe/Dublin" dublin1968Start dublin1968Stop
  ⟨0, 3600⟩ [⟨⟨dublin1968Cut⟩, ⟨3600, 0⟩⟩]

private def dublinFile : Bytes := ⟨include_bytes "Dublin-2025.tzif"⟩
private def lordHoweFile : Bytes := ⟨include_bytes "Lord_Howe-2025.tzif"⟩
private def dublin1968File : Bytes := ⟨include_bytes "Dublin-1968.tzif"⟩

private def unix (second : Int) (extraNanos : Int := 0) : UnixTime :=
  ⟨second * 1000000000 + extraNanos⟩

private def wall (second : Int) (extraNanos : Int := 0) : WallTime :=
  ⟨second * 1000000000 + extraNanos⟩

private def policy (fixture : Option PolicySchedule) (instant : UnixTime) : Option OffsetPolicy :=
  fixture.bind (·.policyAt? instant)

private def resolution (fixture : Option PolicySchedule) (reading : WallTime) : Option LocalResolution :=
  fixture.map (·.namedZone.resolveLocal reading)

private def rawType (fixture : Option PolicySchedule) (file : Bytes) (instant : UnixTime) :
    Option (Int × Bool × List UInt8) := do
  let source ← fixture
  let block ← (parse 200 file).toOption
  let kind ← block.localTypeAt? source.start source.stop instant
  return (kind.offsetSeconds, kind.isDst, kind.designation)

/-- Compare the bounds, initial offset and every dated row of the two finite schedules. -/
private def schedulesAgree (fixture : Option PolicySchedule) (file : Bytes) : Bool :=
  match fixture, parse 200 file with
  | some source, .ok block =>
    match block.toSchedule? source.start source.stop with
    | some wire =>
      let zone := source.namedZone
      wire.start == zone.start.denote && wire.stop == zone.stop.denote &&
        wire.initial.nanoseconds == (Offset.ofSeconds zone.initialOffsetSeconds).nanoseconds &&
        wire.transitions.map (fun t => (t.instant, t.offsetAfter.nanoseconds)) ==
          zone.transitions.map (fun row => (row.instant.denote,
            (Offset.ofSeconds row.offsetAfterSeconds).nanoseconds))
    | none => false
  | _, _ => false

private theorem source_projection :
    schedulesAgree dublin2025 dublinFile = true ∧
    schedulesAgree lordHowe2025 lordHoweFile = true ∧
    schedulesAgree dublin1968 dublin1968File = true := by decide +kernel

private theorem signed_saving :
    policy dublin2025 (unix dublinAdvance (-1)) = some ⟨3600, -3600⟩ ∧
    policy dublin2025 (unix dublinAdvance) = some ⟨3600, 0⟩ ∧
    policy dublin2025 (unix dublinRollback) = some ⟨3600, -3600⟩ ∧
    policy lordHowe2025 (unix lordHoweRollback (-1)) = some ⟨37800, 1800⟩ ∧
    policy lordHowe2025 (unix lordHoweRollback) = some ⟨37800, 0⟩ ∧
    policy lordHowe2025 (unix lordHoweAdvance) = some ⟨37800, 1800⟩ := by decide +kernel

private theorem wire_fields :
    rawType dublin2025 dublinFile (unix dublinAdvance (-1)) =
      some (0, true, [0x47, 0x4d, 0x54]) ∧ -- GMT
    rawType dublin2025 dublinFile (unix dublinAdvance) =
      some (3600, false, [0x49, 0x53, 0x54]) ∧ -- IST
    rawType lordHowe2025 lordHoweFile (unix lordHoweRollback (-1)) =
      some (39600, true, [0x2b, 0x31, 0x31]) ∧ -- +11
    rawType lordHowe2025 lordHoweFile (unix lordHoweRollback) =
      some (37800, false, [0x2b, 0x31, 0x30, 0x33, 0x30]) := by decide +kernel -- +1030

private theorem same_offset_policy_cut :
    policy dublin1968 (unix dublin1968Cut (-1)) = some ⟨0, 3600⟩ ∧
    policy dublin1968 (unix dublin1968Cut) = some ⟨3600, 0⟩ ∧
    rawType dublin1968 dublin1968File (unix dublin1968Cut (-1)) =
      some (3600, true, [0x49, 0x53, 0x54]) ∧
    rawType dublin1968 dublin1968File (unix dublin1968Cut) =
      some (3600, false, [0x49, 0x53, 0x54]) ∧
    resolution dublin1968 (wall (dublin1968Cut + 3600)) =
      some (.unique (unix dublin1968Cut)) := by decide +kernel

private theorem finite_support :
    policy dublin2025 (unix start2025.ticks (-1)) = none ∧
    policy dublin2025 start2025.denote = some ⟨3600, -3600⟩ ∧
    policy dublin2025 stop2025.denote = none ∧
    rawType dublin2025 dublinFile (unix start2025.ticks (-1)) = none ∧
    rawType dublin2025 dublinFile stop2025.denote = none ∧
    (PolicySchedule.ofChanges? "Duplicate" start2025 stop2025 ⟨0, 0⟩
      [⟨⟨dublinAdvance⟩, ⟨0, 1⟩⟩, ⟨⟨dublinAdvance⟩, ⟨0, 2⟩⟩]).isNone = true := by
  decide +kernel

private theorem dublin_gap_fold :
    resolution dublin2025 (wall dublinAdvance) = some .noSolution ∧
    resolution dublin2025 (wall (dublinAdvance + 3600)) = some (.unique (unix dublinAdvance)) ∧
    resolution dublin2025 (wall dublinRollback 1) =
      some (.ambiguous (unix (dublinRollback - 3600) 1) (unix dublinRollback 1) []) := by
  decide +kernel

private theorem lord_howe_gap_fold :
    resolution lordHowe2025 (wall (lordHoweAdvance + 37800) (-1)) =
      some (.unique (unix lordHoweAdvance (-1))) ∧
    resolution lordHowe2025 (wall (lordHoweAdvance + 37800)) = some .noSolution ∧
    resolution lordHowe2025 (wall (lordHoweAdvance + 39600) (-1)) = some .noSolution ∧
    resolution lordHowe2025 (wall (lordHoweAdvance + 39600)) =
      some (.unique (unix lordHoweAdvance)) ∧
    resolution lordHowe2025 (wall (lordHoweRollback + 37800) 1) =
      some (.ambiguous (unix (lordHoweRollback - 1800) 1) (unix lordHoweRollback 1) []) ∧
    resolution lordHowe2025 (wall (lordHoweRollback + 39600)) =
      some (.unique (unix (lordHoweRollback + 1800))) := by decide +kernel

private def lordHoweRoundTrip : Option (List WallTime) := do
  let source ← lordHowe2025
  let zone := source.namedZone
  let reading := wall (lordHoweRollback + 37800) 1
  (zone.resolveLocal reading).candidates.mapM (fun instant => zone.toLocal? instant)

private theorem fold_round_trip :
    lordHoweRoundTrip = some (List.replicate 2 (wall (lordHoweRollback + 37800) 1)) := by
  decide +kernel

#print axioms PolicySchedule.policyAt_map
#print axioms PolicySchedule.policyAt_isSome_iff
#print axioms Rules.offsetAt_bounds
#print axioms source_projection
#print axioms signed_saving
#print axioms wire_fields
#print axioms same_offset_policy_cut
#print axioms finite_support
#print axioms dublin_gap_fold
#print axioms lord_howe_gap_fold
#print axioms fold_round_trip
