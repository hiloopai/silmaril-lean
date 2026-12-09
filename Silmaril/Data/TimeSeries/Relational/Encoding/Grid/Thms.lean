module

public import Silmaril.Data.TimeSeries.Grid.Thms
public import Silmaril.Data.TimeSeries.Relational.Encoding.Thms
import Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Grid

/-!
# Agreement between relational table encodings and `Grid`

Proves that the uniform implicit-schedule (`ImplicitTimeSpec.uniform`), uniform
tick-index (`TickIndexSpec.uniformNat`, `TickIndexSpec.uniformInt`), and additive
delta (`DeltaSpec`) relational table constructors agree with `Grid.TickGrid`,
`Grid.ofGaps`, and `Grid.GapSchedule`.
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries.Relational.Encoding

open Silmaril.Data.TimeSeries.Grid
open Silmaril.Relational

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

namespace ImplicitTimeSpec

/-- `ImplicitTimeSpec.uniform`'s index-to-time map is `TickGrid.atNat`. -/
@[simp] theorem uniform_timeAt [AddMonoid Time]
    (valueCol : I) (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) (i : Nat) :
    (ImplicitTimeSpec.uniform valueCol decodeValue g.origin g.step).timeAt i = g.atNat i := rfl

/-- Any complete `TickGrid.expandSeries` matches `ImplicitTimeSpec.uniform`'s schedule. -/
theorem uniform_matchesSchedule_expandSeries [AddMonoid Time]
    (valueCol : I) (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) {n : Nat} (values : Fin n → Value) :
    MatchesSchedule (ImplicitTimeSpec.uniform valueCol decodeValue g.origin g.step).timeAt
      (PackedSeries.ofSeries (g.expandSeries values)) :=
  fun _ => rfl

/-- Every series strictly decoded by `ImplicitTimeSpec.uniform` carries `g.schedule table.length`. -/
theorem uniform_decodeExact_timestamps [AddMonoid Time]
    (valueCol : I) (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) (table : Table kind Cell) (s : Series table.length Time Value)
    (h : (ImplicitTimeSpec.uniform valueCol decodeValue g.origin g.step).decodeExact table =
      some s) :
    s.timestamps = g.schedule table.length :=
  Proofs.Data.TimeSeries.Relational.Encoding.Grid.implicit_uniform_decodeExact_timestamps
    valueCol decodeValue g table s h

/-- With a total value decoder, `ImplicitTimeSpec.uniform.decodeExact` equals
`TickGrid.expandSeries`. -/
theorem uniform_decodeExact_total [AddMonoid Time]
    (valueCol : I) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (ImplicitTimeSpec.uniform valueCol (fun c => some (value c)) g.origin g.step).decodeExact
        table =
      some (g.expandSeries (fun i => value (table.get i valueCol))) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Grid.implicit_uniform_decodeExact_total
    valueCol value g table

/-- Packed strict decoding under `ImplicitTimeSpec.uniform` agrees with `TickGrid.expandSeries`. -/
theorem uniform_decode_total [AddMonoid Time]
    (valueCol : I) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    ((ImplicitTimeSpec.uniform valueCol (fun c => some (value c)) g.origin g.step).decoder
        .rejectInvalid).decode? table =
      some (PackedSeries.ofSeries (g.expandSeries (fun i => value (table.get i valueCol)))) := by
  rw [Proofs.Data.TimeSeries.Relational.Encoding.Grid.implicit_decodeStrict_eq_decodeExact,
    uniform_decodeExact_total, Option.map_some]

end ImplicitTimeSpec

namespace TickIndexSpec

/-- `TickIndexSpec.uniformNat`'s tick map is `TickGrid.atNat`. -/
@[simp] theorem uniformNat_tickToTime [AddMonoid Time]
    (tickCol valueCol : I)
    (decodeTick : Cell (kind tickCol) → Option Nat)
    (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) :
    (TickIndexSpec.uniformNat tickCol valueCol decodeTick decodeValue g.origin g.step).tickToTime =
      g.atNat := rfl

/-- With total tick and value decoders, `TickIndexSpec.uniformNat.decodeExact` equals
`TickGrid.expandSparseSeries`. -/
theorem uniformNat_decodeExact_total [AddMonoid Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Nat) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (TickIndexSpec.uniformNat tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table =
      some (g.expandSparseSeries
        (fun i => tick (table.get i tickCol))
        (fun i => value (table.get i valueCol))) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Grid.tick_uniformNat_decodeExact_total
    tickCol valueCol tick value g table

/-- Packed strict decoding under `TickIndexSpec.uniformNat` agrees with
`TickGrid.expandSparseSeries`. -/
theorem uniformNat_decode_total [AddMonoid Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Nat) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    ((TickIndexSpec.uniformNat tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decoder
        .rejectInvalid).decode? table =
      some (PackedSeries.ofSeries (g.expandSparseSeries
        (fun i => tick (table.get i tickCol))
        (fun i => value (table.get i valueCol)))) := by
  rw [show ((TickIndexSpec.uniformNat tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decoder
        .rejectInvalid).decode? table =
      ((TickIndexSpec.uniformNat tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table).map
        PackedSeries.ofSeries from decodeListStrict_eq_decodeListExact _ _,
    uniformNat_decodeExact_total, Option.map_some]

/-- `TickIndexSpec.uniformInt`'s tick map is `TickGrid.atInt`. -/
@[simp] theorem uniformInt_tickToTime [AddCommGroup Time]
    (tickCol valueCol : I)
    (decodeTick : Cell (kind tickCol) → Option Int)
    (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) :
    (TickIndexSpec.uniformInt tickCol valueCol decodeTick decodeValue g.origin g.step).tickToTime =
      g.atInt := rfl

/-- With total signed tick and value decoders, `TickIndexSpec.uniformInt.decodeExact` equals
`Series.ofColumns (g.selectInt …)`. -/
theorem uniformInt_decodeExact_total [AddCommGroup Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Int) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (TickIndexSpec.uniformInt tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table =
      some (Series.ofColumns
        (g.selectInt (fun i => tick (table.get i tickCol)))
        (fun i => value (table.get i valueCol))) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Grid.tick_uniformInt_decodeExact_total
    tickCol valueCol tick value g table

/-- Packed strict decoding under `TickIndexSpec.uniformInt` agrees with `TickGrid.selectInt`. -/
theorem uniformInt_decode_total [AddCommGroup Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Int) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    ((TickIndexSpec.uniformInt tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decoder
        .rejectInvalid).decode? table =
      some (PackedSeries.ofSeries (Series.ofColumns
        (g.selectInt (fun i => tick (table.get i tickCol)))
        (fun i => value (table.get i valueCol)))) := by
  rw [show ((TickIndexSpec.uniformInt tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decoder
        .rejectInvalid).decode? table =
      ((TickIndexSpec.uniformInt tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table).map
        PackedSeries.ofSeries from decodeListStrict_eq_decodeListExact _ _,
    uniformInt_decodeExact_total, Option.map_some]

end TickIndexSpec

namespace DeltaSpec

/-- Additive cumulative delta decoding starting from `start` with initial delta `0` and
subsequent gaps `gaps` agrees identically with `Grid.ofGaps start gaps`. -/
theorem decode_ofGaps [AddMonoid Time]
    (spec : DeltaSpec kind Cell Time Time Value)
    (start : Time) {k : Nat} (gaps : Fin k → Time) (values : Fin (k + 1) → Value)
    (table : Table kind Cell)
    (hOrigin : spec.origin = start) (hAdd : spec.addDelta = (· + ·))
    (hLen : table.length = k + 1)
    (hDelta : ∀ i : Fin (k + 1),
      spec.decodeDelta (table.get (i.cast hLen.symm) spec.deltaCol) =
        some (Fin.cases 0 gaps i))
    (hVal : ∀ i : Fin (k + 1),
      spec.decodeValue (table.get (i.cast hLen.symm) spec.valueCol) = some (values i)) :
    (spec.decoder .rejectInvalid).decode? table =
      some (PackedSeries.ofSeries (Series.ofColumns (ofGaps start gaps) values)) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Grid.delta_decode_ofGaps
    spec start gaps values table hOrigin hAdd hLen hDelta hVal

/-- Additive delta decoding of a positive-gap table (`0` followed by `s.gaps`) agrees
identically with `GapSchedule.expandSeries`. -/
theorem decode_gapSchedule [AddMonoid Time] [LT Time]
    (spec : DeltaSpec kind Cell Time Time Value)
    {k : Nat} (s : GapSchedule k Time) (values : Fin (k + 1) → Value)
    (table : Table kind Cell)
    (hOrigin : spec.origin = s.start) (hAdd : spec.addDelta = (· + ·))
    (hLen : table.length = k + 1)
    (hDelta : ∀ i : Fin (k + 1),
      spec.decodeDelta (table.get (i.cast hLen.symm) spec.deltaCol) =
        some (Fin.cases 0 s.gaps i))
    (hVal : ∀ i : Fin (k + 1),
      spec.decodeValue (table.get (i.cast hLen.symm) spec.valueCol) = some (values i)) :
    (spec.decoder .rejectInvalid).decode? table =
      some (PackedSeries.ofSeries (s.expandSeries values)) :=
  decode_ofGaps spec s.start s.gaps values table hOrigin hAdd hLen hDelta hVal

end DeltaSpec

end Silmaril.Data.TimeSeries.Relational.Encoding
