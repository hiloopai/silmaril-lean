module

public import Silmaril.Data.TimeSeries.Relational.Thms
public import Silmaril.Prelude.Godel.Defs
public import Silmaril.Semantics.Relational.Database.Defs
public import Silmaril.Semantics.Relational.FormatRelation.Defs
public import Silmaril.Semantics.Relational.Table.Thms

/-!
# Relational table encodings for typed time series

Connects `Silmaril.Data.TimeSeries.Series` to the generic relational table models
(`Silmaril.Relational.Table`, `AlignedColumns`, `Rows`, `ColumnMap`, `FormatRelation`,
and `Database`).

A table represents a time series through a partial decoder
`TableDecoder Table Time Value` returning `Option (PackedSeries Time Value)`
(`Option (Σ n, Series n Time Value)`), with explicit semantics for:

* **Row order**: list positions (or `Relational.orderRows` for keyed tables) determine
  observation order unless an `OrderPolicy` enforces monotonicity.
* **Duplicate timestamps**: controlled explicitly by `DuplicatePolicy` (`allow`, `reject`,
  `keepFirst`, `keepLast`).
* **Failed / nullable cells**: controlled explicitly by `FailurePolicy` (`rejectInvalid`
  for strict length-preserving decoding, or `dropInvalid` to filter failed rows while
  preserving relative order).

Four concrete encoding schemes are provided, parameterized by pluggable fallible scalar
cell decoders (`Cell → Option Time`, `Cell → Option Value`) so storage-format profiles
(Parquet, Feather, SQLite) can plug in their own scalar decoders directly:

1. `ExplicitColumnSpec`: explicit timestamp and value columns in an arbitrary typed schema.
2. `ImplicitTimeSpec`: value column plus an index-to-time schedule (including uniform grids).
3. `TickIndexSpec`: explicit tick-index and value columns mapped through a tick schedule.
4. `DeltaSpec`: cumulative timestamp deltas from an origin plus a value column.
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries

universe u v w x y

/-- A time series paired with its runtime observation count. -/
abbrev PackedSeries (Time : Type u) (Value : Type v) :=
  Σ n : Nat, Series n Time Value

namespace Series

variable {m n : Nat} {Time Value : Type*}

/-- Reindex a series along a map of observation positions (for example, a permutation
or slice of indices). -/
def reindex (order : Fin m → Fin n) (s : Series n Time Value) : Series m Time Value :=
  ⟨fun i => s.get (order i)⟩

/-- Convert a finite series into a list of observations in index order. -/
def toList (s : Series n Time Value) : List (Observation Time Value) :=
  List.ofFn s.get

/-- View a list of observations as a series indexed by its length. -/
def ofList (obs : List (Observation Time Value)) : Series obs.length Time Value :=
  ⟨obs.get⟩

end Series

namespace PackedSeries

variable {T₁ T₂ V₁ V₂ : Type*}

/-- Number of observations in a packed series. -/
def length (ps : PackedSeries T₁ V₁) : Nat := ps.1

/-- Underlying fixed-length series of a packed series. -/
def series (ps : PackedSeries T₁ V₁) : Series ps.1 T₁ V₁ := ps.2

/-- Pack a fixed-length series with its length. -/
def ofSeries {n : Nat} (s : Series n T₁ V₁) : PackedSeries T₁ V₁ := ⟨n, s⟩

/-- Transform both axes of a packed series without changing its length or order. -/
def map (time : T₁ → T₂) (value : V₁ → V₂) (ps : PackedSeries T₁ V₁) : PackedSeries T₂ V₂ :=
  ⟨ps.1, ps.2.map time value⟩

def mapTime (time : T₁ → T₂) (ps : PackedSeries T₁ V₁) : PackedSeries T₂ V₁ :=
  ps.map time id

def mapValue (value : V₁ → V₂) (ps : PackedSeries T₁ V₁) : PackedSeries T₁ V₂ :=
  ps.map id value

/-- Reindex a packed series along an index map `Fin m → Fin ps.1`. -/
def reindex {m : Nat} (ps : PackedSeries T₁ V₁) (order : Fin m → Fin ps.1) :
    PackedSeries T₁ V₁ :=
  ⟨m, ps.2.reindex order⟩

/-- Convert a packed series to its ordered list of observations. -/
def toList (ps : PackedSeries T₁ V₁) : List (Observation T₁ V₁) :=
  ps.2.toList

/-- Pack a list of observations as a length-indexed series. -/
def ofList (obs : List (Observation T₁ V₁)) : PackedSeries T₁ V₁ :=
  ⟨obs.length, Series.ofList obs⟩

/-- Extensionality for packed series: equal lengths and equal observations at cast indices. -/
theorem ext {a b : PackedSeries T₁ V₁} (hLen : a.1 = b.1)
    (hGet : ∀ i : Fin a.1, a.2.get i = b.2.get (i.cast hLen)) : a = b := by
  rcases a with ⟨n, ⟨fa⟩⟩; rcases b with ⟨m, ⟨fb⟩⟩; dsimp at hLen; subst hLen
  congr 1; congr 1; funext i; exact hGet i

/-- Packed series are isomorphic to ordered lists of observations. -/
def equivList : PackedSeries T₁ V₁ ≃ List (Observation T₁ V₁) where
  toFun := toList
  invFun := ofList
  left_inv ps := by
    rcases ps with ⟨n, ⟨f⟩⟩
    refine ext (List.length_ofFn (f := f)) fun ⟨k, hk⟩ => ?_
    change (List.ofFn f)[k] = f ⟨k, by simpa [ofList, toList, Series.toList] using hk⟩
    exact List.getElem_ofFn _
  right_inv obs := by
    simp [toList, ofList, Series.toList, Series.ofList]

end PackedSeries

namespace Relational.Encoding

open Silmaril.Relational

/-! ## Table reindexing and schema pullback -/

/-- Reorder, slice, or duplicate rows of a typed table along an index map. -/
def reindexTable {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    {m : Nat} (table : Table kind Cell) (order : Fin m → Fin table.length) :
    Table kind Cell :=
  List.ofFn fun i => table.get (order i)

/-- Materialize an indexed `RowId` table into a list table using an explicit row ordering. -/
def tableOfOrderRows {RowId I Kind : Type*} {n : Nat} {kind : I → Kind} {Cell : Kind → Type*}
    (order : Fin n ≃ RowId) (rows : Rows RowId kind Cell) : Table kind Cell :=
  List.ofFn (orderRows order rows)

/-- Pull every row of a typed table back along a schema column map, preserving row order. -/
def pullTable {I J Label Kind : Type*} {source : I → Label} {target : J → Label}
    (map : ColumnMap source target) (kind : Label → Kind) {Cell : Kind → Type*}
    (table : Table (kind ∘ target) Cell) : Table (kind ∘ source) Cell :=
  table.map (map.pullRow kind)

/-! ## Explicit cell-failure, duplicate-timestamp, and row-order policies -/

/-- Semantics for rows whose cell decoding fails (for example, null cells or malformed
scalar timestamps/values). -/
inductive FailurePolicy where
  /-- Any row that fails to decode rejects the entire table (`none`). Preserves table length. -/
  | rejectInvalid
  /-- Rows that fail to decode are omitted; surviving rows keep their relative order. -/
  | dropInvalid
  deriving DecidableEq, Repr

/-- Semantics for repeated decoded timestamps across observations. -/
inductive DuplicatePolicy where
  /-- Keep all observations, including repeated timestamps, in table order. -/
  | allow
  /-- Reject the table (`none`) if any timestamp occurs more than once. -/
  | reject
  /-- Keep the first observation for each timestamp, preserving first-occurrence order. -/
  | keepFirst
  /-- Keep the last observation for each timestamp, preserving last-occurrence order. -/
  | keepLast
  deriving DecidableEq, Repr

/-- Semantics for the order of decoded timestamps across observations. -/
inductive OrderPolicy where
  /-- Accept any timestamp sequence; table row order defines observation index order. -/
  | preserveRowOrder
  /-- Reject the table (`none`) unless consecutive timestamps are non-decreasing (`≤`). -/
  | requireNonDecreasing
  /-- Reject the table (`none`) unless consecutive timestamps are strictly increasing (`<`). -/
  | requireStrictlyIncreasing
  deriving DecidableEq, Repr

/-- Combined decoding policy specifying failure, duplicate, and order semantics.
When applied to a row-level decoder, stages execute in order:
1. cell failure handling (`failure`),
2. duplicate timestamp handling (`duplicates`),
3. timestamp order validation (`order`). -/
structure DecodingPolicy where
  failure : FailurePolicy := .rejectInvalid
  duplicates : DuplicatePolicy := .allow
  order : OrderPolicy := .preserveRowOrder
  deriving DecidableEq, Repr

/-- Default strict policy: reject any invalid/null cell, allow duplicate timestamps,
and preserve table row order (matching `Series.ofTable`). -/
def DecodingPolicy.strict : DecodingPolicy := {}

/-! ## Executable list-level decoding and policy combinators -/

/-- Universe-polymorphic option traversal over a list. Fails iff any element maps to `none`. -/
def optionMapM {α : Type u} {β : Type v} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, optionMapM f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Length preservation for `optionMapM`. -/
theorem optionMapM_length {α : Type u} {β : Type v} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optionMapM f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [optionMapM] at h; subst h; rfl
  | cons x xs ih =>
    unfold optionMapM at h
    cases hx : f x <;> cases hxs : optionMapM f xs <;> simp [hx, hxs] at h
    subst h; simp [ih hxs]

/-- Strict row-wise decoding: succeeds iff every row decodes, preserving length and order. -/
def decodeListStrict {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    Option (PackedSeries Time Value) :=
  (optionMapM decodeRow rows).map PackedSeries.ofList

/-- Exact-length strict row-wise decoding returning a `Series` indexed by `rows.length`. -/
def decodeListExact {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    Option (Series rows.length Time Value) :=
  match h : optionMapM decodeRow rows with
  | none => none
  | some obs => some ⟨fun i => obs.get (i.cast (optionMapM_length h).symm)⟩

/-- Filtering row-wise decoding: drops rows that decode to `none`, preserving relative order. -/
def decodeListDrop {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    PackedSeries Time Value :=
  PackedSeries.ofList (rows.filterMap decodeRow)

/-- Apply a `FailurePolicy` to a row-wise partial decoder over a list of rows. -/
def applyFailurePolicy {Row Time Value : Type*} (policy : FailurePolicy)
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    Option (PackedSeries Time Value) :=
  match policy with
  | .rejectInvalid => decodeListStrict decodeRow rows
  | .dropInvalid => some (decodeListDrop decodeRow rows)

/-- Auxiliary accumulator for `keepFirstDuplicates`. -/
def keepFirstAux {Time Value : Type*} [DecidableEq Time] (seen : List Time) :
    List (Observation Time Value) → List (Observation Time Value)
  | [] => []
  | o :: rest =>
    if o.timestamp ∈ seen then keepFirstAux seen rest
    else o :: keepFirstAux (o.timestamp :: seen) rest

/-- Retain the first observation for each distinct timestamp in order. -/
def keepFirstDuplicates {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) : List (Observation Time Value) :=
  keepFirstAux [] obs

/-- Retain the last observation for each distinct timestamp in order. -/
def keepLastDuplicates {Time Value : Type*} [DecidableEq Time] :
    List (Observation Time Value) → List (Observation Time Value)
  | [] => []
  | o :: rest =>
    if o.timestamp ∈ rest.map Observation.timestamp then keepLastDuplicates rest
    else o :: keepLastDuplicates rest

/-- Apply a `DuplicatePolicy` to an ordered list of observations. -/
def applyDuplicatePolicyList {Time Value : Type*} [DecidableEq Time]
    (policy : DuplicatePolicy) (obs : List (Observation Time Value)) :
    Option (List (Observation Time Value)) :=
  match policy with
  | .allow => some obs
  | .reject => if (obs.map Observation.timestamp).Nodup then some obs else none
  | .keepFirst => some (keepFirstDuplicates obs)
  | .keepLast => some (keepLastDuplicates obs)

/-- Apply a `DuplicatePolicy` to a packed series. -/
def applyDuplicatePolicy {Time Value : Type*} [DecidableEq Time]
    (policy : DuplicatePolicy) (ps : PackedSeries Time Value) :
    Option (PackedSeries Time Value) :=
  (applyDuplicatePolicyList policy ps.toList).map PackedSeries.ofList

/-- Executable check that consecutive elements of a list satisfy relation `r`. -/
def isChainList {α : Type*} (r : α → α → Prop) [DecidableRel r] : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (r a b) && isChainList r (b :: rest)

/-- Apply an `OrderPolicy` using explicit decidable `le` and `lt` relations. -/
def applyOrderPolicyByList {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (policy : OrderPolicy) (obs : List (Observation Time Value)) :
    Option (List (Observation Time Value)) :=
  match policy with
  | .preserveRowOrder => some obs
  | .requireNonDecreasing =>
    if isChainList le (obs.map Observation.timestamp) then some obs else none
  | .requireStrictlyIncreasing =>
    if isChainList lt (obs.map Observation.timestamp) then some obs else none

/-- Apply an `OrderPolicy` to a packed series using explicit decidable `le` and `lt` relations. -/
def applyOrderPolicyBy {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (policy : OrderPolicy) (ps : PackedSeries Time Value) :
    Option (PackedSeries Time Value) :=
  (applyOrderPolicyByList le lt policy ps.toList).map PackedSeries.ofList

/-- Apply an `OrderPolicy` using the type's standard `≤` and `<` relations. -/
def applyOrderPolicy {Time Value : Type*} [LE Time] [LT Time]
    [DecidableRel (fun a b : Time => a ≤ b)] [DecidableRel (fun a b : Time => a < b)]
    (policy : OrderPolicy) (ps : PackedSeries Time Value) :
    Option (PackedSeries Time Value) :=
  applyOrderPolicyBy (· ≤ ·) (· < ·) policy ps

/-- Apply duplicate handling followed by timestamp-order checking to a packed series. -/
def applySeriesPolicyBy {Time Value : Type*} [DecidableEq Time]
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (duplicates : DuplicatePolicy) (order : OrderPolicy) (ps : PackedSeries Time Value) :
    Option (PackedSeries Time Value) :=
  (applyDuplicatePolicy duplicates ps).bind (applyOrderPolicyBy le lt order)

/-! ## Generic partial table decoder, representation relation, and transport -/

/-- A partial decoder interpreting a table carrier as a length-indexed time series.
Returning `none` means the table does not conform to the encoding or its policy. -/
structure TableDecoder (Table : Type u) (Time : Type v) (Value : Type w) where
  decode? : Table → Option (PackedSeries Time Value)

namespace TableDecoder

variable {Carrier Carrier₁ Carrier₂ Carrier₃ : Type*} {T₁ T₂ T₃ V₁ V₂ V₃ : Type*}

@[ext] theorem ext {a b : TableDecoder Carrier T₁ V₁} (h : a.decode? = b.decode?) : a = b := by
  cases a; cases b; cases h; rfl

/-- Relational reading: `table` represents packed series `series` under `dec`. -/
def Represents (dec : TableDecoder Carrier T₁ V₁) (table : Carrier)
    (series : PackedSeries T₁ V₁) : Prop :=
  dec.decode? table = some series

/-- Fixed-length relational reading: `table` represents `s : Series n T₁ V₁` under `dec`. -/
def RepresentsSeries (dec : TableDecoder Carrier T₁ V₁) (table : Carrier)
    {n : Nat} (s : Series n T₁ V₁) : Prop :=
  dec.Represents table ⟨n, s⟩

/-- Contravariant transport along a total table conversion `Carrier₁ → Carrier₂`. -/
def contramap (f : Carrier₁ → Carrier₂) (dec : TableDecoder Carrier₂ T₁ V₁) :
    TableDecoder Carrier₁ T₁ V₁ :=
  ⟨fun t => dec.decode? (f t)⟩

/-- Contravariant transport along a fallible table conversion `Carrier₁ → Option Carrier₂`
(for example, schema-checking a dynamic Parquet, Feather, or SQLite table). -/
def contramapOption (f : Carrier₁ → Option Carrier₂) (dec : TableDecoder Carrier₂ T₁ V₁) :
    TableDecoder Carrier₁ T₁ V₁ :=
  ⟨fun t => match f t with | none => none | some u => dec.decode? u⟩

/-- Covariant transport along a total packed-series transformation. -/
def mapSeries (g : PackedSeries T₁ V₁ → PackedSeries T₂ V₂) (dec : TableDecoder Carrier T₁ V₁) :
    TableDecoder Carrier T₂ V₂ :=
  ⟨fun t => (dec.decode? t).map g⟩

/-- Covariant Kleisli transport along a partial packed-series transformation. -/
def bindSeries (k : PackedSeries T₁ V₁ → Option (PackedSeries T₂ V₂))
    (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₂ V₂ :=
  ⟨fun t => match dec.decode? t with | none => none | some ps => k ps⟩

/-- Transform decoded timestamps and values via total functions. -/
def mapAxes (ft : T₁ → T₂) (fv : V₁ → V₂) (dec : TableDecoder Carrier T₁ V₁) :
    TableDecoder Carrier T₂ V₂ :=
  dec.mapSeries (PackedSeries.map ft fv)

def mapTime (ft : T₁ → T₂) (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₂ V₁ :=
  dec.mapAxes ft id

def mapValue (fv : V₁ → V₂) (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₁ V₂ :=
  dec.mapAxes id fv

/-- Post-decode every observation's timestamp and value fallibly. Any observation failure
fails the whole decoded series. -/
def bindAxes (ft : T₁ → Option T₂) (fv : V₁ → Option V₂) (dec : TableDecoder Carrier T₁ V₁) :
    TableDecoder Carrier T₂ V₂ :=
  dec.bindSeries fun ps =>
    decodeListStrict (fun o =>
      match ft o.timestamp, fv o.value with
      | some t, some v => some ⟨t, v⟩
      | _, _ => none) ps.toList

def bindTime (ft : T₁ → Option T₂) (dec : TableDecoder Carrier T₁ V₁) :
    TableDecoder Carrier T₂ V₁ :=
  dec.bindAxes ft some

def bindValue (fv : V₁ → Option V₂) (dec : TableDecoder Carrier T₁ V₁) :
    TableDecoder Carrier T₁ V₂ :=
  dec.bindAxes some fv

/-- Attach duplicate-timestamp handling to any table decoder. -/
def withDuplicates [DecidableEq T₁] (policy : DuplicatePolicy)
    (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₁ V₁ :=
  dec.bindSeries (applyDuplicatePolicy policy)

/-- Attach timestamp-order checking (using explicit `le` and `lt`) to any table decoder. -/
def withOrderBy (le lt : T₁ → T₁ → Prop) [DecidableRel le] [DecidableRel lt]
    (policy : OrderPolicy) (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₁ V₁ :=
  dec.bindSeries (applyOrderPolicyBy le lt policy)

/-- Attach timestamp-order checking (using standard `≤` and `<`) to any table decoder. -/
def withOrder [LE T₁] [LT T₁]
    [DecidableRel (fun a b : T₁ => a ≤ b)] [DecidableRel (fun a b : T₁ => a < b)]
    (policy : OrderPolicy) (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₁ V₁ :=
  dec.bindSeries (applyOrderPolicy policy)

/-- Attach duplicate and order policies (in that order) to any table decoder. -/
def withSeriesPolicyBy [DecidableEq T₁] (le lt : T₁ → T₁ → Prop)
    [DecidableRel le] [DecidableRel lt]
    (duplicates : DuplicatePolicy) (order : OrderPolicy)
    (dec : TableDecoder Carrier T₁ V₁) : TableDecoder Carrier T₁ V₁ :=
  dec.bindSeries (applySeriesPolicyBy le lt duplicates order)

/-- Transport a row-oriented table decoder to aligned columns. -/
def toAlignedColumns {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (dec : TableDecoder (Table kind Cell) T₁ V₁) :
    TableDecoder (AlignedColumns kind Cell) T₁ V₁ :=
  dec.contramap AlignedColumns.toRows

/-- Lift a byte-to-table `FormatRelation` to a byte-to-series `FormatRelation`.
A byte sequence represents `series` iff it parses to some table representing `series`. -/
def formatRelation (dec : TableDecoder Carrier T₁ V₁) (rel : FormatRelation Carrier) :
    FormatRelation (PackedSeries T₁ V₁) :=
  fun bytes series => ∃ table, rel bytes table ∧ dec.Represents table series

/-- Image of a `FormatRelation` under `dec.decode?` when universes coincide. -/
def optionFormatRelation {Carrier T V : Type u} (dec : TableDecoder Carrier T V)
    (rel : FormatRelation Carrier) : FormatRelation (Option (PackedSeries T V)) :=
  FormatRelation.image dec.decode? rel

end TableDecoder

/-! ## Reuse of `Silmaril.Godel.Codec` and `Silmaril.Relational.Database` -/

/-- A lawful table codec for packed time series, directly reusing `Silmaril.Godel.Codec`. -/
abbrev TableCodec (Table : Type u) (Time : Type v) (Value : Type w) :=
  Silmaril.Godel.Codec (PackedSeries Time Value) Table

namespace TableCodec

/-- View any `TableCodec` as a `TableDecoder`. -/
def toDecoder {Table Time Value : Type*} (codec : TableCodec Table Time Value) :
    TableDecoder Table Time Value :=
  ⟨codec.decode?⟩

/-- Transport a `TableCodec` along an equivalence of table representations
(for example, `AlignedColumns.rowsEquiv`). -/
def equivTable {Table₁ Table₂ Time Value : Type*} (e : Table₁ ≃ Table₂)
    (codec : TableCodec Table₁ Time Value) : TableCodec Table₂ Time Value where
  encode ps := e (codec.encode ps)
  decode? t := codec.decode? (e.symm t)
  decode_encode ps := by simp

end TableCodec

/-- Decode the table stored at `name` in a packed relational database using a
schema-indexed family of time-series decoders. -/
def decodePackedDatabase {Name Schema Time Value : Type*} {Tables : Schema → Type*}
    (db : Database.Packed Name Tables)
    (dec : (schema : Schema) → TableDecoder (Tables schema) Time Value)
    (name : Name) : Option (PackedSeries Time Value) :=
  match db name with
  | none => none
  | some entry => (dec entry.fst).decode? entry.snd

/-- Decode the table stored at `name` in a dependent relational database. -/
def decodeDependentDatabase {Name Schema Time Value : Type*} {Tables : Schema → Type*}
    (db : Database.Dependent Name Tables)
    (dec : (schema : Schema) → TableDecoder (Tables schema) Time Value)
    (name : Name) : Option (PackedSeries Time Value) :=
  decodePackedDatabase db.pack dec name

/-! ## Canonical minimal table schemas -/

/-- Canonical two-column index for explicit timestamp/value or delta/value tables. -/
inductive TwoCol where
  | first
  | second
  deriving DecidableEq, Repr

/-- Cell family for a two-column table with column types `First` and `Second`. -/
def twoColCell (First Second : Type u) : TwoCol → Type u
  | .first => First
  | .second => Second

/-- Build a canonical two-column row. -/
def mkTwoColRow {First Second : Type u} (a : First) (b : Second) :
    Row (id : TwoCol → TwoCol) (twoColCell First Second)
  | .first => a
  | .second => b

/-- Canonical single-column cell family for implicit-timestamp value-only tables. -/
def oneColCell (ValueCell : Type u) : Unit → Type u := fun _ => ValueCell

/-- Build a canonical single-column row. -/
def mkOneColRow {ValueCell : Type u} (v : ValueCell) :
    Row (id : Unit → Unit) (oneColCell ValueCell) := fun _ => v

/-! ## Scheme 1: Explicit timestamp and value columns -/

/-- Specification of an explicit-column time-series encoding over any typed relational schema.
Both `decodeTime` and `decodeValue` are fallible so format profiles (Parquet, Feather,
SQLite) can directly plug in scalar or nullable cell decoders. -/
structure ExplicitColumnSpec {I Kind : Type*} (kind : I → Kind) (Cell : Kind → Type*)
    (Time Value : Type*) where
  timeCol : I
  valueCol : I
  decodeTime : Cell (kind timeCol) → Option Time
  decodeValue : Cell (kind valueCol) → Option Value

namespace ExplicitColumnSpec

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- Decode a single row into an observation. Fails if either column fails to decode. -/
def decodeRow (spec : ExplicitColumnSpec kind Cell Time Value) (row : Row kind Cell) :
    Option (Observation Time Value) :=
  match spec.decodeTime (row spec.timeCol), spec.decodeValue (row spec.valueCol) with
  | some t, some v => some ⟨t, v⟩
  | _, _ => none

/-- Exact-length strict decoder over a typed table. -/
def decodeExact (spec : ExplicitColumnSpec kind Cell Time Value) (table : Table kind Cell) :
    Option (Series table.length Time Value) :=
  decodeListExact spec.decodeRow table

/-- Packed table decoder parameterized by its cell-failure policy (default: strict). -/
def decoder (spec : ExplicitColumnSpec kind Cell Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (Table kind Cell) Time Value :=
  ⟨applyFailurePolicy failure spec.decodeRow⟩

/-- Aligned-column decoder for the same explicit-column specification. -/
def alignedDecoder (spec : ExplicitColumnSpec kind Cell Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (AlignedColumns kind Cell) Time Value :=
  (spec.decoder failure).toAlignedColumns

/-- Exact-length decoder over a `RowId`-indexed table given an explicit row enumeration. -/
def decodeOrderedRows {RowId : Type*} {n : Nat}
    (spec : ExplicitColumnSpec kind Cell Time Value)
    (order : Fin n ≃ RowId) (rows : Rows RowId kind Cell) :
    Option (Series n Time Value) :=
  (decodeExact spec (tableOfOrderRows order rows)).map fun s =>
    s.reindex (Equiv.cast (congrArg Fin (List.length_ofFn (f := orderRows order rows)).symm))

/-- Pull an explicit-column specification forward along a `ColumnMap` from `source` to `target`. -/
def pushAlongColumnMap {J Label : Type*} {source : I → Label} {target : J → Label}
    (map : ColumnMap source target) (labelKind : Label → Kind)
    (spec : ExplicitColumnSpec (labelKind ∘ source) Cell Time Value) :
    ExplicitColumnSpec (labelKind ∘ target) Cell Time Value where
  timeCol := map.index spec.timeCol
  valueCol := map.index spec.valueCol
  decodeTime c := spec.decodeTime (cast (congrArg (Cell ∘ labelKind) (map.label_eq spec.timeCol)) c)
  decodeValue c := spec.decodeValue (cast (congrArg (Cell ∘ labelKind) (map.label_eq spec.valueCol)) c)

/-- Encode a packed series into a typed table using total cell encoders and a row constructor
(supporting tables with extra metadata columns). -/
def encodeWith (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime : Time → Cell (kind spec.timeCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Table kind Cell :=
  ps.toList.map fun o => mkRow (encodeTime o.timestamp) (encodeValue o.value)

/-- Fallible encoding of a packed series into a typed table (for example, when timestamp
encoding checks range bounds such as signed 64-bit ticks). -/
def encodeWith? (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime? : Time → Option (Cell (kind spec.timeCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Option (Table kind Cell) :=
  optionMapM (fun o =>
    match encodeTime? o.timestamp, encodeValue? o.value with
    | some tc, some vc => some (mkRow tc vc)
    | _, _ => none) ps.toList

/-- Build a canonical two-column explicit specification from two fallible scalar decoders. -/
def canonical {TimeCell ValueCell : Type u}
    (decodeTime : TimeCell → Option Time) (decodeValue : ValueCell → Option Value) :
    ExplicitColumnSpec (id : TwoCol → TwoCol) (twoColCell TimeCell ValueCell) Time Value where
  timeCol := .first
  valueCol := .second
  decodeTime := decodeTime
  decodeValue := decodeValue

end ExplicitColumnSpec

/-! ## Scheme 2: Implicit index-to-time and uniform grid timestamps -/

/-- Predicate asserting that every observation in `ps` carries the timestamp assigned by
`timeAt` to its position. -/
def MatchesSchedule {Time Value : Type*} (timeAt : Nat → Time)
    (ps : PackedSeries Time Value) : Prop :=
  ∀ i : Fin ps.1, (ps.2.get i).timestamp = timeAt i.val

/-- Specification of an implicit-timestamp encoding where timestamps are generated from
each row's 0-based table index by `timeAt`. Under `FailurePolicy.dropInvalid`, each
surviving observation retains the timestamp `timeAt i` of its original table position `i`. -/
structure ImplicitTimeSpec {I Kind : Type*} (kind : I → Kind) (Cell : Kind → Type*)
    (Time Value : Type*) where
  valueCol : I
  decodeValue : Cell (kind valueCol) → Option Value
  timeAt : Nat → Time

namespace ImplicitTimeSpec

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- Uniform grid schedule `i ↦ origin + i • step` in any additive monoid (including
`Nat`, `Int`, `ℚ`, `ℝ`). -/
def uniform [AddMonoid Time] (valueCol : I)
    (decodeValue : Cell (kind valueCol) → Option Value)
    (origin step : Time) : ImplicitTimeSpec kind Cell Time Value where
  valueCol := valueCol
  decodeValue := decodeValue
  timeAt i := origin + i • step

/-- Pair each row of a table with its 0-based row position. -/
def indexedRows (table : Table kind Cell) : List (Nat × Row kind Cell) :=
  List.ofFn fun i : Fin table.length => (i.val, table.get i)

/-- Decode one `(rowIndex, row)` pair using the implicit schedule. -/
def decodeIndexedRow (spec : ImplicitTimeSpec kind Cell Time Value)
    (entry : Nat × Row kind Cell) : Option (Observation Time Value) :=
  (spec.decodeValue (entry.2 spec.valueCol)).map fun v => ⟨spec.timeAt entry.1, v⟩

/-- Exact-length strict decoder for an implicit-timestamp table. -/
def decodeExact (spec : ImplicitTimeSpec kind Cell Time Value) (table : Table kind Cell) :
    Option (Series table.length Time Value) :=
  (decodeListExact spec.decodeIndexedRow (indexedRows table)).map fun s =>
    s.reindex (Equiv.cast (congrArg Fin (List.length_ofFn (f := fun i : Fin table.length => (i.val, table.get i))).symm))

/-- Packed table decoder for an implicit-timestamp table. Under `dropInvalid`, surviving
rows preserve their original table-position timestamps `spec.timeAt i`. -/
def decoder (spec : ImplicitTimeSpec kind Cell Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (Table kind Cell) Time Value :=
  ⟨fun table => applyFailurePolicy failure spec.decodeIndexedRow (indexedRows table)⟩

/-- Aligned-column decoder for an implicit-timestamp table. -/
def alignedDecoder (spec : ImplicitTimeSpec kind Cell Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (AlignedColumns kind Cell) Time Value :=
  (spec.decoder failure).toAlignedColumns

/-- Encode a packed series by storing only its values (timestamps are erased and must
match `spec.timeAt` for lossless roundtrip). -/
def encodeWith (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Table kind Cell :=
  ps.toList.map fun o => mkRow (encodeValue o.value)

/-- Canonical single-column implicit-timestamp specification. -/
def canonical {ValueCell : Type u} (decodeValue : ValueCell → Option Value)
    (timeAt : Nat → Time) :
    ImplicitTimeSpec (id : Unit → Unit) (oneColCell ValueCell) Time Value where
  valueCol := ()
  decodeValue := decodeValue
  timeAt := timeAt

end ImplicitTimeSpec

/-! ## Scheme 3: Explicit tick-index column -/

/-- Specification of an encoding storing explicit integer/abstract tick indices alongside
values, mapped into timestamps via `tickToTime`. Supports sparse or irregular grids while
reusing explicit-column decoding. -/
structure TickIndexSpec {I Kind : Type*} (kind : I → Kind) (Cell : Kind → Type*)
    (Tick Time Value : Type*) where
  tickCol : I
  valueCol : I
  decodeTick : Cell (kind tickCol) → Option Tick
  decodeValue : Cell (kind valueCol) → Option Value
  tickToTime : Tick → Time

namespace TickIndexSpec

variable {I Kind Tick Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- Uniform natural-number tick schedule `k ↦ origin + k • step`. -/
def uniformNat [AddMonoid Time] (tickCol valueCol : I)
    (decodeTick : Cell (kind tickCol) → Option Nat)
    (decodeValue : Cell (kind valueCol) → Option Value)
    (origin step : Time) : TickIndexSpec kind Cell Nat Time Value where
  tickCol := tickCol
  valueCol := valueCol
  decodeTick := decodeTick
  decodeValue := decodeValue
  tickToTime k := origin + k • step

/-- Uniform signed-integer tick schedule `k ↦ origin + k • step`. -/
def uniformInt [AddGroup Time] (tickCol valueCol : I)
    (decodeTick : Cell (kind tickCol) → Option Int)
    (decodeValue : Cell (kind valueCol) → Option Value)
    (origin step : Time) : TickIndexSpec kind Cell Int Time Value where
  tickCol := tickCol
  valueCol := valueCol
  decodeTick := decodeTick
  decodeValue := decodeValue
  tickToTime k := origin + k • step

/-- Reduce a tick-index specification to an `ExplicitColumnSpec` by mapping `tickToTime`
over `decodeTick`. -/
def toExplicit (spec : TickIndexSpec kind Cell Tick Time Value) :
    ExplicitColumnSpec kind Cell Time Value where
  timeCol := spec.tickCol
  valueCol := spec.valueCol
  decodeTime c := (spec.decodeTick c).map spec.tickToTime
  decodeValue := spec.decodeValue

/-- Exact-length strict decoder for a tick-indexed table. -/
def decodeExact (spec : TickIndexSpec kind Cell Tick Time Value) (table : Table kind Cell) :
    Option (Series table.length Time Value) :=
  spec.toExplicit.decodeExact table

/-- Packed table decoder for a tick-indexed table. -/
def decoder (spec : TickIndexSpec kind Cell Tick Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (Table kind Cell) Time Value :=
  spec.toExplicit.decoder failure

/-- Aligned-column decoder for a tick-indexed table. -/
def alignedDecoder (spec : TickIndexSpec kind Cell Tick Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (AlignedColumns kind Cell) Time Value :=
  spec.toExplicit.alignedDecoder failure

/-- Fallible encoding of a packed series via a partial inverse `timeToTick?`. -/
def encodeWith? (spec : TickIndexSpec kind Cell Tick Time Value)
    (timeToTick? : Time → Option Tick)
    (encodeTick? : Tick → Option (Cell (kind spec.tickCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.tickCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Option (Table kind Cell) :=
  spec.toExplicit.encodeWith?
    (fun t => match timeToTick? t with | none => none | some k => encodeTick? k)
    encodeValue? mkRow ps

end TickIndexSpec

/-! ## Scheme 4: Irregular delta-encoded timestamps -/

/-- Specification of an irregular delta-encoded time series. Row `0` has timestamp
`addDelta origin Δ₀`, and row `i + 1` has timestamp `addDelta tᵢ Δᵢ₊₁`.

Because cumulative timestamps depend on every preceding delta, a failing delta cell
always rejects the table (`none`). Under `FailurePolicy.dropInvalid`, rows with a valid
delta and a failing value cell still advance the running timestamp clock before being
omitted. -/
structure DeltaSpec {I Kind : Type*} (kind : I → Kind) (Cell : Kind → Type*)
    (Delta Time Value : Type*) where
  deltaCol : I
  valueCol : I
  decodeDelta : Cell (kind deltaCol) → Option Delta
  decodeValue : Cell (kind valueCol) → Option Value
  origin : Time
  addDelta : Time → Delta → Time

namespace DeltaSpec

variable {I Kind Delta Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- Strict cumulative delta decoding over a list of rows starting from `prev`. -/
def decodeListStrictAux (spec : DeltaSpec kind Cell Delta Time Value) :
    Time → List (Row kind Cell) → Option (List (Observation Time Value))
  | _, [] => some []
  | prev, row :: rest =>
    match spec.decodeDelta (row spec.deltaCol), spec.decodeValue (row spec.valueCol) with
    | some d, some v =>
      let t := spec.addDelta prev d
      match decodeListStrictAux spec t rest with
      | none => none
      | some tail => some (⟨t, v⟩ :: tail)
    | _, _ => none

/-- Value-dropping cumulative delta decoding: a missing delta fails the whole decode
because the running timestamp cannot advance; a missing value advances the running
timestamp and drops the observation. -/
def decodeListDropValuesAux (spec : DeltaSpec kind Cell Delta Time Value) :
    Time → List (Row kind Cell) → Option (List (Observation Time Value))
  | _, [] => some []
  | prev, row :: rest =>
    match spec.decodeDelta (row spec.deltaCol) with
    | none => none
    | some d =>
      let t := spec.addDelta prev d
      match decodeListDropValuesAux spec t rest with
      | none => none
      | some tail =>
        match spec.decodeValue (row spec.valueCol) with
        | none => some tail
        | some v => some (⟨t, v⟩ :: tail)

/-- Exact-length strict decoder for a delta-encoded table. -/
def decodeExact (spec : DeltaSpec kind Cell Delta Time Value) (table : Table kind Cell) :
    Option (Series table.length Time Value) :=
  match h : spec.decodeListStrictAux spec.origin table with
  | none => none
  | some obs =>
    have hlen : obs.length = table.length := by
      generalize spec.origin = prev at h
      induction table generalizing prev obs with
      | nil => simp [decodeListStrictAux] at h; subst h; rfl
      | cons r rs ih =>
        unfold decodeListStrictAux at h
        cases hd : spec.decodeDelta (r spec.deltaCol) with
        | none => simp [hd] at h
        | some d =>
          cases hv : spec.decodeValue (r spec.valueCol) with
          | none => simp [hd, hv] at h
          | some v =>
            cases ht : decodeListStrictAux spec (spec.addDelta prev d) rs with
            | none => simp [hd, hv, ht] at h
            | some tail =>
              simp [hd, hv, ht] at h
              subst h
              simp [ih _ _ ht]
    some ⟨fun i => obs.get (i.cast hlen.symm)⟩

/-- Packed table decoder for a delta-encoded table. -/
def decoder (spec : DeltaSpec kind Cell Delta Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (Table kind Cell) Time Value :=
  ⟨fun table =>
    match failure with
    | .rejectInvalid => (spec.decodeListStrictAux spec.origin table).map PackedSeries.ofList
    | .dropInvalid => (spec.decodeListDropValuesAux spec.origin table).map PackedSeries.ofList⟩

/-- Aligned-column decoder for a delta-encoded table. -/
def alignedDecoder (spec : DeltaSpec kind Cell Delta Time Value)
    (failure : FailurePolicy := .rejectInvalid) :
    TableDecoder (AlignedColumns kind Cell) Time Value :=
  (spec.decoder failure).toAlignedColumns

/-- Auxiliary total delta encoder accumulating `prev` across an observation list. -/
def encodeListAux (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell) :
    Time → List (Observation Time Value) → Table kind Cell
  | _, [] => []
  | prev, o :: rest =>
    mkRow (encodeDelta (subTime o.timestamp prev)) (encodeValue o.value) ::
      encodeListAux spec subTime encodeDelta encodeValue mkRow o.timestamp rest

/-- Total delta encoding of a packed series (for example, with signed deltas in an
additive group). -/
def encodeWith (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Table kind Cell :=
  spec.encodeListAux subTime encodeDelta encodeValue mkRow spec.origin ps.toList

/-- Auxiliary fallible delta encoder (for example, nonnegative `Nat` deltas or
range-checked `Int64` deltas). -/
def encodeListAux? (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime? : Time → Time → Option Delta)
    (encodeDelta? : Delta → Option (Cell (kind spec.deltaCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell) :
    Time → List (Observation Time Value) → Option (Table kind Cell)
  | _, [] => some []
  | prev, o :: rest =>
    match subTime? o.timestamp prev with
    | none => none
    | some d =>
      match encodeDelta? d, encodeValue? o.value with
      | some dc, some vc =>
        match encodeListAux? spec subTime? encodeDelta? encodeValue? mkRow o.timestamp rest with
        | none => none
        | some tail => some (mkRow dc vc :: tail)
      | _, _ => none

/-- Fallible delta encoding of a packed series. -/
def encodeWith? (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime? : Time → Time → Option Delta)
    (encodeDelta? : Delta → Option (Cell (kind spec.deltaCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (ps : PackedSeries Time Value) : Option (Table kind Cell) :=
  spec.encodeListAux? subTime? encodeDelta? encodeValue? mkRow spec.origin ps.toList

/-- Canonical two-column delta specification. -/
def canonical {DeltaCell ValueCell : Type u}
    (decodeDelta : DeltaCell → Option Delta) (decodeValue : ValueCell → Option Value)
    (origin : Time) (addDelta : Time → Delta → Time) :
    DeltaSpec (id : TwoCol → TwoCol) (twoColCell DeltaCell ValueCell) Delta Time Value where
  deltaCol := .first
  valueCol := .second
  decodeDelta := decodeDelta
  decodeValue := decodeValue
  origin := origin
  addDelta := addDelta

end DeltaSpec

end Relational.Encoding

end Silmaril.Data.TimeSeries
