module

public import Silmaril.Formats.Feather.V1.Int32.Defs
import Silmaril.Proofs.Formats.Feather.V1.Int32

public section

/-! Bridge between the profile checker `readPlainInt32` and the independent
whole-file relation `Wire`. -/

namespace Silmaril.Formats.Feather.V1.Int32

open Silmaril

/-- A successful check yields the whole-file relation for its observation. -/
theorem readPlainInt32_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : Observation} (read : readPlainInt32 framing = .ok observation) :
    ∃ table columns, Wire framing table columns observation :=
  Proofs.Formats.Feather.V1.Int32.readPlainInt32_sound read

/-- Every file in the relation is accepted, with the related observation. -/
theorem readPlainInt32_complete {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {columns : List (List Int)} {observation : Observation}
    (wire : Wire framing table columns observation) :
    readPlainInt32 framing = .ok observation :=
  Proofs.Formats.Feather.V1.Int32.readPlainInt32_complete wire

theorem readPlainInt32_eq_ok_iff {input : KBytes} {framing : LegacyFraming input}
    {observation : Observation} :
    readPlainInt32 framing = .ok observation ↔
      ∃ table columns, Wire framing table columns observation :=
  ⟨readPlainInt32_sound, fun ⟨_, _, wire⟩ => readPlainInt32_complete wire⟩

/-- A framed file determines its observation. -/
theorem Wire.observation_unique {input : KBytes} {framing : LegacyFraming input}
    {table table' : Table} {columns columns' : List (List Int)}
    {observation observation' : Observation}
    (wire : Wire framing table columns observation)
    (wire' : Wire framing table' columns' observation') : observation = observation' :=
  Except.ok.inj ((readPlainInt32_complete wire).symm.trans (readPlainInt32_complete wire'))

/-- A column buffer read by the checker is the indexed specification. -/
theorem readValues_eq (input : KBytes) (position count : Nat) :
    readValues input position count = columnValues input position count :=
  Proofs.Formats.Feather.V1.Int32.readValues_eq input count position

end Silmaril.Formats.Feather.V1.Int32
