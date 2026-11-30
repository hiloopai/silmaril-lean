module

import Silmaril.Numeric.TimeZone.Database.Defs

open Silmaril.Numeric.TimeZone Silmaril.Numeric.Timestamp

private def zone : NamedZone :=
  ⟨"Example/Zone", ⟨0⟩, ⟨40⟩, 0, [⟨⟨10⟩, 20⟩, ⟨⟨20⟩, 10⟩, ⟨⟨30⟩, 0⟩], by decide⟩

private def snapshot : Database := ⟨fun
  | "Example/Zone" => some (.zone zone)
  | "Example/Link" => some (.alias "Example/Intermediate")
  | "Example/Intermediate" => some (.alias "Example/Zone")
  | "Missing/Link" => some (.alias "Missing/Zone")
  | "Cycle/A" => some (.alias "Cycle/B")
  | "Cycle/B" => some (.alias "Cycle/A")
  | _ => none⟩

private def fold : Database.Query LocalResolution :=
  ⟨"Example/Link", 2, .resolveLocal (⟨30000000001⟩ : WallTime)⟩

-- The first transition skips wall readings in [10s, 30s). At 30s + 1ns
-- three distinct UTC segments have preimages, all carried through the aliases.
example : (snapshot.query { fold with operation := .resolveLocal (⟨10⟩ : Ticks .localReading .second) }).result =
    .ok .noSolution := by cbv

example : (snapshot.query fold).result =
    .ok (.ambiguous ⟨10000000001⟩ ⟨20000000001⟩ [⟨30000000001⟩]) := by cbv

example : (snapshot.query fold).trace =
    [⟨"Example/Link", some (.alias "Example/Intermediate")⟩,
      ⟨"Example/Intermediate", some (.alias "Example/Zone")⟩,
      ⟨"Example/Zone", some (.zone zone)⟩] := by cbv

example : (snapshot.query ⟨"Example/Zone", 0, .toLocal (⟨10000⟩ : Ticks .utcInstant .millisecond)⟩).result =
    .ok (some ⟨30000000000⟩) := by cbv

example : (snapshot.query ⟨"Example/Zone", 0, .toLocal (⟨40⟩ : Ticks .utcInstant .second)⟩).result =
    .ok none := by cbv

example : (snapshot.query { fold with key := "Missing/Zone" }).result =
    .error (.unknownName "Missing/Zone") := by cbv

example : snapshot.query { fold with key := "Missing/Link" } =
    ⟨[⟨"Missing/Link", some (.alias "Missing/Zone")⟩, ⟨"Missing/Zone", none⟩],
      .error (.missingTarget "Missing/Zone")⟩ := by cbv

private def additional : Database := ⟨fun
  | "Missing/Zone" => some (.alias "Example/Zone")
  | _ => none⟩

example : ((snapshot.union additional).query { fold with key := "Missing/Link" }).result =
    .ok (.ambiguous ⟨10000000001⟩ ⟨20000000001⟩ [⟨30000000001⟩]) := by cbv

example : snapshot.query { fold with key := "Cycle/A", maxHops := 1 } =
    ⟨[⟨"Cycle/A", some (.alias "Cycle/B")⟩, ⟨"Cycle/B", some (.alias "Cycle/A")⟩],
      .error (.cycle "Cycle/A")⟩ := by cbv

example : snapshot.query { fold with maxHops := 1 } =
    ⟨[⟨"Example/Link", some (.alias "Example/Intermediate")⟩,
      ⟨"Example/Intermediate", some (.alias "Example/Zone")⟩],
      .error (.hopLimit "Example/Intermediate")⟩ := by cbv
