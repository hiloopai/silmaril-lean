module

public import Silmaril.Data.TimeSeries.Grid.Thms
public import Silmaril.Data.TimeSeries.Relational.Encoding.Thms

/-! Proofs connecting `Relational.Encoding` uniform and delta table constructors
to `Silmaril.Data.TimeSeries.Grid`. -/

public section

namespace Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Grid

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Grid
open Silmaril.Data.TimeSeries.Relational.Encoding
open Silmaril.Relational

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

private theorem val_equivCast_fin {m n : Nat} (h : m = n) (i : Fin m) :
    ((Equiv.cast (congrArg Fin h)) i).val = i.val := by
  subst h; rfl

theorem implicit_decodeStrict_eq_decodeExact (spec : ImplicitTimeSpec kind Cell Time Value)
    (table : Table kind Cell) :
    (spec.decoder .rejectInvalid).decode? table =
      (spec.decodeExact table).map PackedSeries.ofSeries := by
  change decodeListStrict spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table) =
    ((decodeListExact spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table)).map _).map
      PackedSeries.ofSeries
  rw [decodeListStrict_eq_decodeListExact]
  cases decodeListExact spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table) with
  | none => rfl
  | some s =>
    simp only [Option.map_some]
    congr 1
    have hlen : (ImplicitTimeSpec.indexedRows table).length = table.length := List.length_ofFn
    refine PackedSeries.ext hlen fun i => ?_
    simp only [PackedSeries.ofSeries]
    congr 1
    exact Fin.ext (val_equivCast_fin hlen.symm (i.cast hlen)).symm

theorem implicit_uniform_decodeExact_timestamps [AddMonoid Time]
    (valueCol : I) (decodeValue : Cell (kind valueCol) → Option Value)
    (g : TickGrid Time) (table : Table kind Cell)
    (s : Series table.length Time Value)
    (h : (ImplicitTimeSpec.uniform valueCol decodeValue g.origin g.step).decodeExact table =
      some s) :
    s.timestamps = g.schedule table.length := by
  have hdec :
      ((ImplicitTimeSpec.uniform valueCol decodeValue g.origin g.step).decoder
        .rejectInvalid).decode? table = some (PackedSeries.ofSeries s) := by
    rw [implicit_decodeStrict_eq_decodeExact, h]
    rfl
  have hsched := ImplicitTimeSpec.matchesSchedule_of_decode _ table _ hdec
  funext i
  exact hsched i

theorem implicit_uniform_decodeExact_total [AddMonoid Time]
    (valueCol : I) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (ImplicitTimeSpec.uniform valueCol (fun c => some (value c)) g.origin g.step).decodeExact
        table =
      some (g.expandSeries (fun i => value (table.get i valueCol))) := by
  let spec := ImplicitTimeSpec.uniform valueCol (fun c => some (value c)) g.origin g.step
  let hlen : (ImplicitTimeSpec.indexedRows table).length = table.length :=
    List.length_ofFn
  let expected : Series (ImplicitTimeSpec.indexedRows table).length Time Value :=
    ⟨fun i => ⟨g.atNat i.val, value (table.get (i.cast hlen) valueCol)⟩⟩
  have hlist : decodeListExact spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table) =
      some expected := by
    refine (decodeListExact_eq_some_iff spec.decodeIndexedRow
      (ImplicitTimeSpec.indexedRows table) expected).mpr fun i => ?_
    have hget : (ImplicitTimeSpec.indexedRows table).get i =
        (i.val, table.get (i.cast hlen)) := by
      rw [List.get_eq_getElem]
      simp [ImplicitTimeSpec.indexedRows, List.get_eq_getElem]
      rfl
    rw [hget]
    rfl
  unfold ImplicitTimeSpec.decodeExact
  change (decodeListExact spec.decodeIndexedRow (ImplicitTimeSpec.indexedRows table)).map _ = _
  rw [hlist, Option.map_some]
  congr 1
  apply congrArg Series.mk
  funext i
  have hval : ((Equiv.cast (congrArg Fin hlen.symm)) i).val = i.val :=
    val_equivCast_fin hlen.symm i
  have hcast : ((Equiv.cast (congrArg Fin hlen.symm)) i).cast hlen = i :=
    Fin.ext hval
  change Observation.mk (g.atNat ((Equiv.cast (congrArg Fin hlen.symm)) i).val)
      (value (table.get (((Equiv.cast (congrArg Fin hlen.symm)) i).cast hlen) valueCol)) =
    Observation.mk (g.atNat i.val) (value (table.get i valueCol))
  rw [hval, hcast]

theorem tick_uniformNat_decodeExact_total [AddMonoid Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Nat) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (TickIndexSpec.uniformNat tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table =
      some (g.expandSparseSeries
        (fun i => tick (table.get i tickCol))
        (fun i => value (table.get i valueCol))) := by
  let spec := TickIndexSpec.uniformNat tickCol valueCol
    (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step
  refine (decodeListExact_eq_some_iff spec.toExplicit.decodeRow table _).mpr fun i => ?_
  rfl

theorem tick_uniformInt_decodeExact_total [AddCommGroup Time]
    (tickCol valueCol : I)
    (tick : Cell (kind tickCol) → Int) (value : Cell (kind valueCol) → Value)
    (g : TickGrid Time) (table : Table kind Cell) :
    (TickIndexSpec.uniformInt tickCol valueCol
        (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step).decodeExact table =
      some (Series.ofColumns
        (g.selectInt (fun i => tick (table.get i tickCol)))
        (fun i => value (table.get i valueCol))) := by
  let spec := TickIndexSpec.uniformInt tickCol valueCol
    (fun c => some (tick c)) (fun c => some (value c)) g.origin g.step
  refine (decodeListExact_eq_some_iff spec.toExplicit.decodeRow table _).mpr fun i => ?_
  rfl

private theorem ofGaps_succ_shift [AddMonoid Time] {k : Nat} (prev : Time)
    (gaps : Fin (k + 1) → Time) :
    ∀ j : Fin (k + 1),
      ofGaps (prev + gaps 0) (fun m => gaps m.succ) j = ofGaps prev gaps j.succ := by
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ m ih =>
    simp only [ofGaps_succ, ih]
    rfl

private theorem delta_decodeListStrictAux_ofGaps [AddMonoid Time]
    (spec : DeltaSpec kind Cell Time Time Value)
    (hAdd : spec.addDelta = (· + ·)) :
    ∀ {k : Nat} (prev : Time) (gaps : Fin k → Time)
      (values : Fin k → Value) (rows : Table kind Cell)
      (hLen : rows.length = k)
      (_ : ∀ i : Fin k, spec.decodeDelta (rows.get (i.cast hLen.symm) spec.deltaCol) =
        some (gaps i))
      (_ : ∀ i : Fin k, spec.decodeValue (rows.get (i.cast hLen.symm) spec.valueCol) =
        some (values i)),
      spec.decodeListStrictAux prev rows =
        some (List.ofFn fun i : Fin k => Observation.mk (ofGaps prev gaps i.succ) (values i))
  | 0, _, _, _, [], _, _, _ => rfl
  | _ + 1, prev, gaps, values, row :: rest, hLen, hDelta, hVal => by
    have hRestLen : rest.length = _ := Nat.succ.inj hLen
    have hd0 : spec.decodeDelta (row spec.deltaCol) = some (gaps 0) := hDelta 0
    have hv0 : spec.decodeValue (row spec.valueCol) = some (values 0) := hVal 0
    have hrec := delta_decodeListStrictAux_ofGaps spec hAdd
      (prev + gaps 0) (fun i => gaps i.succ) (fun i => values i.succ) rest hRestLen
      (fun i => hDelta i.succ) (fun i => hVal i.succ)
    unfold DeltaSpec.decodeListStrictAux
    rw [hd0, hv0, hAdd]
    change (match spec.decodeListStrictAux (prev + gaps 0) rest with
      | none => none
      | some tail => some (Observation.mk (prev + gaps 0) (values 0) :: tail)) = _
    rw [hrec]
    dsimp only
    rw [List.ofFn_succ]
    congr 1
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [ofGaps_succ_shift]

theorem delta_decode_ofGaps [AddMonoid Time]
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
      some (PackedSeries.ofSeries (Series.ofColumns (ofGaps start gaps) values)) := by
  cases table with
  | nil => cases hLen
  | cons row rest =>
    have hRestLen : rest.length = k := Nat.succ.inj hLen
    have hd0 : spec.decodeDelta (row spec.deltaCol) = some 0 := hDelta 0
    have hv0 : spec.decodeValue (row spec.valueCol) = some (values 0) := hVal 0
    have hrec := delta_decodeListStrictAux_ofGaps spec hAdd
      start gaps (fun i => values i.succ) rest hRestLen
      (fun i => hDelta i.succ) (fun i => hVal i.succ)
    change (spec.decodeListStrictAux spec.origin (row :: rest)).map PackedSeries.ofList = _
    unfold DeltaSpec.decodeListStrictAux
    rw [hOrigin, hd0, hv0, hAdd]
    change ((match spec.decodeListStrictAux (start + 0) rest with
      | none => none
      | some tail => some (Observation.mk (start + 0) (values 0) :: tail)).map
      PackedSeries.ofList) = _
    rw [add_zero, hrec, Option.map_some]
    congr 1
    apply PackedSeries.ext (by simp [PackedSeries.ofSeries, PackedSeries.ofList])
    intro i
    change (Observation.mk start (values 0) :: List.ofFn fun j : Fin k =>
      Observation.mk (ofGaps start gaps j.succ) (values j.succ))[i.val] =
      Observation.mk (ofGaps start gaps (i.cast _)) (values (i.cast _))
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.val_succ, List.getElem_cons_succ, List.getElem_ofFn]
      rfl

end Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Grid
