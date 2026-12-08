module

public import Silmaril.Data.TimeSeries.Relational.Encoding.Defs
import Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Laws

/-!
# Laws and verified codecs for relational time-series table encodings

Public theorem header for `Silmaril.Data.TimeSeries.Relational.Encoding`:
* Packed-series / list equivalence and reindexing laws.
* Explicit cell-failure, duplicate-timestamp, and timestamp-order policy laws.
* Contravariant and covariant `TableDecoder` transport, `FormatRelation` lifting,
  `Database` lookup, and `Silmaril.Godel.Codec` integration.
* Sound table reindexing (`reindexTable`, `orderRows`) and `ColumnMap` pullback laws.
* Checked roundtrip and composability laws for `ExplicitColumnSpec`, `ImplicitTimeSpec`,
  `TickIndexSpec`, and `DeltaSpec`.
-/

@[expose] public section

namespace Silmaril.Data.TimeSeries

open Silmaril.Relational
open Silmaril.Data.TimeSeries.Relational.Encoding

/-! ## Packed series and reindexing laws -/

namespace Series

variable {k m n : Nat} {Time Value : Type*}

@[simp] theorem get_reindex (order : Fin m → Fin n) (s : Series n Time Value) (i : Fin m) :
    (s.reindex order).get i = s.get (order i) := rfl

@[simp] theorem reindex_id (s : Series n Time Value) : s.reindex id = s := rfl

theorem reindex_reindex (e₁ : Fin m → Fin n) (e₂ : Fin k → Fin m) (s : Series n Time Value) :
    (s.reindex e₁).reindex e₂ = s.reindex (e₁ ∘ e₂) := rfl

/-- Permutation of observation indices preserves duplicate-freeness of timestamps. -/
theorem nodup_timestamps_reindex_iff (s : Series n Time Value) (order : Fin m ≃ Fin n) :
    ((s.reindex order).toList.map Observation.timestamp).Nodup ↔
      (s.toList.map Observation.timestamp).Nodup :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.nodup_timestamps_reindex_iff s order

end Series

namespace PackedSeries

variable {T₁ T₂ V₁ V₂ : Type*}

@[simp] theorem ofList_toList (ps : PackedSeries T₁ V₁) : ofList ps.toList = ps :=
  equivList.left_inv ps

@[simp] theorem toList_ofList (obs : List (Observation T₁ V₁)) : (ofList obs).toList = obs :=
  equivList.right_inv obs

theorem toList_injective : Function.Injective (toList : PackedSeries T₁ V₁ → List (Observation T₁ V₁)) :=
  equivList.injective

@[simp] theorem length_ofList (obs : List (Observation T₁ V₁)) : (ofList obs).1 = obs.length := rfl

@[simp] theorem length_toList (ps : PackedSeries T₁ V₁) : ps.toList.length = ps.1 :=
  List.length_ofFn

@[simp] theorem map_id (ps : PackedSeries T₁ V₁) : ps.map id id = ps := rfl

end PackedSeries

namespace Relational.Encoding

universe u v w

/-! ## List decoding and policy laws -/

theorem optionMapM_eq_some_iff {α : Type u} {β : Type v} (f : α → Option β)
    (xs : List α) (ys : List β) :
    optionMapM f xs = some ys ↔
      ∃ (h : ys.length = xs.length),
        ∀ i : Fin xs.length, f (xs.get i) = some (ys.get (i.cast h.symm)) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.optionMapM_eq_some_iff f xs ys

theorem optionMapM_eq_none_iff {α : Type u} {β : Type v} (f : α → Option β) (xs : List α) :
    optionMapM f xs = none ↔ ∃ x ∈ xs, f x = none :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.optionMapM_eq_none_iff f xs

theorem optionMapM_some {α : Type u} {β : Type v} (f : α → β) (xs : List α) :
    optionMapM (fun x => some (f x)) xs = some (xs.map f) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.optionMapM_some f xs

theorem optionMapM_map {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) (f : α → β) (xs : List α) :
    optionMapM g (xs.map f) = optionMapM (fun x => g (f x)) xs :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.optionMapM_map g f xs

theorem decodeListExact_eq_some_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (s : Series rows.length Time Value) :
    decodeListExact decodeRow rows = some s ↔
      ∀ i : Fin rows.length, decodeRow (rows.get i) = some (s.get i) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListExact_eq_some_iff decodeRow rows s

theorem decodeListExact_eq_none_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListExact decodeRow rows = none ↔ ∃ r ∈ rows, decodeRow r = none :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListExact_eq_none_iff decodeRow rows

/-- Strict packed decoding is the packed image of exact-length decoding. -/
theorem decodeListStrict_eq_decodeListExact {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListStrict decodeRow rows =
      (decodeListExact decodeRow rows).map PackedSeries.ofSeries :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListStrict_eq_decodeListExact decodeRow rows

theorem decodeListStrict_eq_some_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (ps : PackedSeries Time Value) :
    decodeListStrict decodeRow rows = some ps ↔
      ∃ (h : ps.1 = rows.length),
        ∀ i : Fin rows.length, decodeRow (rows.get i) = some (ps.2.get (i.cast h.symm)) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListStrict_eq_some_iff decodeRow rows ps

theorem decodeListStrict_eq_none_iff {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    decodeListStrict decodeRow rows = none ↔ ∃ r ∈ rows, decodeRow r = none :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListStrict_eq_none_iff decodeRow rows

theorem length_decodeListDrop_le {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row) :
    (decodeListDrop decodeRow rows).1 ≤ rows.length :=
  List.length_filterMap_le decodeRow rows

/-- When every row decodes cleanly, strict and drop-invalid decoding agree. -/
theorem decodeListStrict_eq_drop_of_all_some {Row Time Value : Type*}
    (decodeRow : Row → Option (Observation Time Value)) (rows : List Row)
    (hAll : ∀ r ∈ rows, (decodeRow r).isSome = true) :
    decodeListStrict decodeRow rows = some (decodeListDrop decodeRow rows) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListStrict_eq_drop_of_all_some decodeRow rows hAll

/-! ## Duplicate-timestamp and timestamp-order policy laws -/

@[simp] theorem applyDuplicatePolicy_allow {Time Value : Type*} [DecidableEq Time]
    (ps : PackedSeries Time Value) :
    applyDuplicatePolicy .allow ps = some ps := by
  simp [applyDuplicatePolicy, applyDuplicatePolicyList]

theorem applyDuplicatePolicy_reject_iff {Time Value : Type*} [DecidableEq Time]
    (ps ps' : PackedSeries Time Value) :
    applyDuplicatePolicy .reject ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).Nodup :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.applyDuplicatePolicy_reject_iff ps ps'

theorem keepFirstDuplicates_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    ((keepFirstDuplicates obs).map Observation.timestamp).Nodup :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepFirstAux_nodup [] obs

theorem keepFirstDuplicates_length_le {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    (keepFirstDuplicates obs).length ≤ obs.length :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepFirstAux_length_le [] obs

theorem keepFirstDuplicates_of_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value))
    (hnodup : (obs.map Observation.timestamp).Nodup) :
    keepFirstDuplicates obs = obs :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepFirstAux_of_nodup [] obs hnodup
    (fun _ h => nomatch h)

theorem keepFirstDuplicates_idem {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    keepFirstDuplicates (keepFirstDuplicates obs) = keepFirstDuplicates obs :=
  keepFirstDuplicates_of_nodup _ (keepFirstDuplicates_nodup obs)

theorem keepLastDuplicates_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    ((keepLastDuplicates obs).map Observation.timestamp).Nodup :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepLastDuplicates_nodup obs

theorem keepLastDuplicates_length_le {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    (keepLastDuplicates obs).length ≤ obs.length :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepLastDuplicates_length_le obs

theorem keepLastDuplicates_of_nodup {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value))
    (hnodup : (obs.map Observation.timestamp).Nodup) :
    keepLastDuplicates obs = obs :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.keepLastDuplicates_of_nodup obs hnodup

theorem keepLastDuplicates_idem {Time Value : Type*} [DecidableEq Time]
    (obs : List (Observation Time Value)) :
    keepLastDuplicates (keepLastDuplicates obs) = keepLastDuplicates obs :=
  keepLastDuplicates_of_nodup _ (keepLastDuplicates_nodup obs)

/-- Every non-`allow` duplicate policy produces a series with duplicate-free timestamps. -/
theorem applyDuplicatePolicy_nodup {Time Value : Type*} [DecidableEq Time]
    {policy : DuplicatePolicy} (hNotAllow : policy ≠ .allow)
    {ps ps' : PackedSeries Time Value} (h : applyDuplicatePolicy policy ps = some ps') :
    (ps'.toList.map Observation.timestamp).Nodup :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.applyDuplicatePolicy_nodup hNotAllow h

theorem isChainList_iff {α : Type*} (r : α → α → Prop) [DecidableRel r] (l : List α) :
    isChainList r l = true ↔ l.IsChain r :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.isChainList_iff r l

@[simp] theorem applyOrderPolicyBy_preserve {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (ps : PackedSeries Time Value) :
    applyOrderPolicyBy le lt .preserveRowOrder ps = some ps := by
  simp [applyOrderPolicyBy, applyOrderPolicyByList]

theorem applyOrderPolicyBy_nonDecreasing_iff {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (ps ps' : PackedSeries Time Value) :
    applyOrderPolicyBy le lt .requireNonDecreasing ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).IsChain le :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.applyOrderPolicyBy_nonDecreasing_iff le lt ps ps'

theorem applyOrderPolicyBy_strictlyIncreasing_iff {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt]
    (ps ps' : PackedSeries Time Value) :
    applyOrderPolicyBy le lt .requireStrictlyIncreasing ps = some ps' ↔
      ps' = ps ∧ (ps.toList.map Observation.timestamp).IsChain lt :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.applyOrderPolicyBy_strictlyIncreasing_iff le lt ps ps'

/-- Strict increasing order under a strict order automatically rules out duplicate timestamps. -/
theorem nodup_of_strictlyIncreasing {Time Value : Type*}
    (le lt : Time → Time → Prop) [DecidableRel le] [DecidableRel lt] [IsStrictOrder Time lt]
    {ps ps' : PackedSeries Time Value}
    (h : applyOrderPolicyBy le lt .requireStrictlyIncreasing ps = some ps') :
    (ps'.toList.map Observation.timestamp).Nodup := by
  rcases (applyOrderPolicyBy_strictlyIncreasing_iff le lt ps ps').mp h with ⟨rfl, hchain⟩
  exact Proofs.Data.TimeSeries.Relational.Encoding.Laws.nodup_of_isChain_strictOrder lt hchain

/-! ## Generic `TableDecoder` transport, `FormatRelation`, `Database`, and `TableCodec` laws -/

namespace TableDecoder

variable {Carrier Carrier₁ Carrier₂ Carrier₃ : Type*} {T₁ T₂ T₃ V₁ V₂ V₃ : Type*}

@[simp] theorem contramap_id (dec : TableDecoder Carrier T₁ V₁) :
    dec.contramap id = dec := rfl

theorem contramap_comp (f : Carrier₁ → Carrier₂) (g : Carrier₂ → Carrier₃)
    (dec : TableDecoder Carrier₃ T₁ V₁) :
    (dec.contramap g).contramap f = dec.contramap (g ∘ f) := rfl

theorem represents_contramap_iff (f : Carrier₁ → Carrier₂) (dec : TableDecoder Carrier₂ T₁ V₁)
    (table : Carrier₁) (ps : PackedSeries T₁ V₁) :
    (dec.contramap f).Represents table ps ↔ dec.Represents (f table) ps := Iff.rfl

theorem contramapOption_some (f : Carrier₁ → Carrier₂) (dec : TableDecoder Carrier₂ T₁ V₁) :
    dec.contramapOption (fun t => some (f t)) = dec.contramap f := rfl

theorem contramapOption_comp (f : Carrier₁ → Option Carrier₂) (g : Carrier₂ → Option Carrier₃)
    (dec : TableDecoder Carrier₃ T₁ V₁) :
    (dec.contramapOption g).contramapOption f =
      dec.contramapOption (fun t => match f t with | none => none | some u => g u) := by
  apply ext; funext t; dsimp only [contramapOption]; cases f t <;> rfl

theorem represents_contramapOption_iff (f : Carrier₁ → Option Carrier₂)
    (dec : TableDecoder Carrier₂ T₁ V₁) (table : Carrier₁) (ps : PackedSeries T₁ V₁) :
    (dec.contramapOption f).Represents table ps ↔
      ∃ table', f table = some table' ∧ dec.Represents table' ps := by
  cases hf : f table <;> simp [Represents, contramapOption, hf]

@[simp] theorem mapSeries_id (dec : TableDecoder Carrier T₁ V₁) :
    dec.mapSeries id = dec := by
  apply ext; funext t; simp [mapSeries]

theorem mapSeries_comp (g₁ : PackedSeries T₁ V₁ → PackedSeries T₂ V₂)
    (g₂ : PackedSeries T₂ V₂ → PackedSeries T₃ V₃) (dec : TableDecoder Carrier T₁ V₁) :
    (dec.mapSeries g₁).mapSeries g₂ = dec.mapSeries (g₂ ∘ g₁) := by
  apply ext; funext t; simp [mapSeries, Option.map_map]

@[simp] theorem bindSeries_some (dec : TableDecoder Carrier T₁ V₁) :
    dec.bindSeries some = dec := by
  apply ext; funext t; dsimp only [bindSeries]; cases dec.decode? t <;> rfl

theorem bindSeries_assoc (k₁ : PackedSeries T₁ V₁ → Option (PackedSeries T₂ V₂))
    (k₂ : PackedSeries T₂ V₂ → Option (PackedSeries T₃ V₃))
    (dec : TableDecoder Carrier T₁ V₁) :
    (dec.bindSeries k₁).bindSeries k₂ =
      dec.bindSeries (fun ps => match k₁ ps with | none => none | some ps' => k₂ ps') := by
  apply ext; funext t; dsimp only [bindSeries]; cases dec.decode? t <;> rfl

/-- Table-side contravariant transport commutes with series-side Kleisli transport. -/
theorem contramap_bindSeries (f : Carrier₁ → Carrier₂)
    (k : PackedSeries T₁ V₁ → Option (PackedSeries T₂ V₂))
    (dec : TableDecoder Carrier₂ T₁ V₁) :
    (dec.bindSeries k).contramap f = (dec.contramap f).bindSeries k := rfl

@[simp] theorem toAlignedColumns_ofRows {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (dec : TableDecoder (Table kind Cell) T₁ V₁) (table : Table kind Cell) :
    dec.toAlignedColumns.decode? (AlignedColumns.ofRows table) = dec.decode? table := by
  simp [toAlignedColumns, contramap]

theorem represents_toAlignedColumns_ofRows_iff {I Kind : Type*} {kind : I → Kind}
    {Cell : Kind → Type*} (dec : TableDecoder (Table kind Cell) T₁ V₁)
    (table : Table kind Cell) (ps : PackedSeries T₁ V₁) :
    dec.toAlignedColumns.Represents (AlignedColumns.ofRows table) ps ↔ dec.Represents table ps := by
  simp [Represents, toAlignedColumns_ofRows]

/-- Lifting byte-to-table relations is monotone in the format relation. -/
theorem formatRelation_mono (dec : TableDecoder Carrier T₁ V₁)
    {r₁ r₂ : FormatRelation Carrier} (h : r₁ ≤ r₂) :
    dec.formatRelation r₁ ≤ dec.formatRelation r₂ := by
  rintro bytes ps ⟨table, hrel, hrep⟩
  exact ⟨table, h bytes table hrel, hrep⟩

/-- Pulling a decoder back along `f` matches pushing a `FormatRelation` forward by `image f`. -/
theorem formatRelation_contramap_image {A B : Type u} (f : A → B)
    (dec : TableDecoder B T₁ V₁) (rel : FormatRelation A) :
    (dec.contramap f).formatRelation rel = dec.formatRelation (FormatRelation.image f rel) := by
  funext bytes ps; apply propext
  exact ⟨fun ⟨a, hr, hd⟩ => ⟨f a, ⟨a, rfl, hr⟩, hd⟩, fun ⟨_, ⟨a, rfl, hr⟩, hd⟩ => ⟨a, hr, hd⟩⟩

/-- Morphisms in `FormatObject` transport induced time-series `FormatRelation`s soundly. -/
theorem formatRelation_hom {A B : FormatObject} (m : FormatObject.Hom A B)
    (dec : TableDecoder B.Table T₁ V₁) :
    (dec.contramap m.toFun).formatRelation A.relation ≤ dec.formatRelation B.relation := by
  rintro bytes ps ⟨table, hrel, hrep⟩
  exact ⟨m.toFun table, m.preserves bytes table hrel, hrep⟩

/-- Lifting commutes with binary joins of format relations (such as version lattices). -/
theorem formatRelation_sup (dec : TableDecoder Carrier T₁ V₁)
    (r₁ r₂ : FormatRelation Carrier) :
    dec.formatRelation (r₁ ⊔ r₂) = dec.formatRelation r₁ ⊔ dec.formatRelation r₂ := by
  funext bytes ps; apply propext
  exact ⟨fun ⟨t, h, hd⟩ => h.elim (fun h₁ => Or.inl ⟨t, h₁, hd⟩) (fun h₂ => Or.inr ⟨t, h₂, hd⟩),
    fun h => h.elim (fun ⟨t, h₁, hd⟩ => ⟨t, Or.inl h₁, hd⟩) (fun ⟨t, h₂, hd⟩ => ⟨t, Or.inr h₂, hd⟩)⟩

/-- Lifting commutes with arbitrary joins of format relations. -/
theorem formatRelation_iSup {ι : Sort*} (dec : TableDecoder Carrier T₁ V₁)
    (r : ι → FormatRelation Carrier) :
    dec.formatRelation (⨆ i, r i) = ⨆ i, dec.formatRelation (r i) := by
  funext bytes ps; apply propext; simp only [FormatRelation.iSup_eval, formatRelation]
  exact ⟨fun ⟨t, ⟨i, hi⟩, hd⟩ => ⟨i, t, hi, hd⟩, fun ⟨i, t, hi, hd⟩ => ⟨t, ⟨i, hi⟩, hd⟩⟩

theorem formatRelation_bindSeries (dec : TableDecoder Carrier T₁ V₁)
    (k : PackedSeries T₁ V₁ → Option (PackedSeries T₂ V₂))
    (rel : FormatRelation Carrier) (bytes : Silmaril.Formats.Bytes)
    (ps : PackedSeries T₂ V₂) :
    (dec.bindSeries k).formatRelation rel bytes ps ↔
      ∃ ps₀, dec.formatRelation rel bytes ps₀ ∧ k ps₀ = some ps := by
  constructor
  · rintro ⟨t, hr, hd⟩; cases h : dec.decode? t with
    | none => simp [Represents, bindSeries, h] at hd
    | some ps₀ => exact ⟨ps₀, ⟨t, hr, h⟩, by simpa [Represents, bindSeries, h] using hd⟩
  · rintro ⟨ps₀, ⟨t, hr, h⟩, hk⟩
    exact ⟨t, hr, by change (match dec.decode? t with | none => none | some p => k p) = _; rw [h]; exact hk⟩

end TableDecoder

namespace TableCodec

theorem represents_encode {Carrier Time Value : Type*}
    (codec : TableCodec Carrier Time Value) (ps : PackedSeries Time Value) :
    codec.toDecoder.Represents (codec.encode ps) ps :=
  codec.decode_encode ps

theorem equivTable_toDecoder {Carrier₁ Carrier₂ Time Value : Type*}
    (e : Carrier₁ ≃ Carrier₂) (codec : TableCodec Carrier₁ Time Value) :
    (codec.equivTable e).toDecoder = codec.toDecoder.contramap e.symm := rfl

end TableCodec

@[simp] theorem decodePackedDatabase_unpack_pack {Name Schema Time Value : Type*}
    {Tables : Schema → Type*} (db : Database.Packed Name Tables)
    (dec : (schema : Schema) → TableDecoder (Tables schema) Time Value) (name : Name) :
    decodeDependentDatabase db.unpack dec name = decodePackedDatabase db dec name := by
  dsimp only [decodeDependentDatabase, decodePackedDatabase, Database.Dependent.pack,
    Database.Packed.unpack, Database.Packed.catalog, Database.packEntry, Database.unpackPayload]
  cases db name <;> rfl

/-! ## Sound table reindexing and schema `ColumnMap` pullback laws -/

@[simp] theorem length_reindexTable {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    {m : Nat} (table : Table kind Cell) (order : Fin m → Fin table.length) :
    (reindexTable table order).length = m :=
  List.length_ofFn

@[simp] theorem reindexTable_id {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Table kind Cell) :
    reindexTable table id = table :=
  List.ofFn_get table

/-- Reindexing a decodable table along any index map (slice, reorder, duplicate) yields
the reindexed series. -/
theorem decodeListExact_reindexTable_of_some {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m → Fin table.length)
    (s : Series table.length Time Value)
    (h : decodeListExact decodeRow table = some s) :
    decodeListExact decodeRow (reindexTable table order) =
      some ((s.reindex order).reindex
        (Equiv.cast (congrArg Fin (List.length_ofFn (f := fun i => table.get (order i)))))) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListExact_reindexTable_of_some
    decodeRow table order s h

/-- Bijective row reordering commutes exactly with row-wise decoding, preserving both
success and failure. -/
theorem decodeListExact_reindexTable_equiv {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m ≃ Fin table.length) :
    decodeListExact decodeRow (reindexTable table order) =
      (decodeListExact decodeRow table).map fun s =>
        (s.reindex order).reindex
          (Equiv.cast (congrArg Fin (List.length_ofFn (f := fun i => table.get (order i))))) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListExact_reindexTable_equiv
    decodeRow table order

/-- Packed version of bijective row-reordering commutativity. -/
theorem decodeListStrict_reindexTable_equiv {I Kind Time Value : Type*}
    {kind : I → Kind} {Cell : Kind → Type*} {m : Nat}
    (decodeRow : Row kind Cell → Option (Observation Time Value))
    (table : Table kind Cell) (order : Fin m ≃ Fin table.length) :
    decodeListStrict decodeRow (reindexTable table order) =
      (decodeListExact decodeRow table).map fun s =>
        PackedSeries.ofSeries (s.reindex order) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeListStrict_reindexTable_equiv
    decodeRow table order

/-! ## Scheme 1 (`ExplicitColumnSpec`) laws and codecs -/

namespace ExplicitColumnSpec

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- With total cell decoders, `ExplicitColumnSpec.decodeExact` agrees with `Series.ofTable`. -/
theorem decodeExact_total (timeCol valueCol : I)
    (f : Cell (kind timeCol) → Time) (g : Cell (kind valueCol) → Value)
    (table : Table kind Cell) :
    ({ timeCol := timeCol, valueCol := valueCol,
       decodeTime := fun c => some (f c),
       decodeValue := fun c => some (g c) : ExplicitColumnSpec kind Cell Time Value }).decodeExact table =
      some ((Series.ofTable table timeCol valueCol).map f g) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.explicit_decodeExact_total timeCol valueCol f g table

@[simp] theorem alignedDecoder_ofRows (spec : ExplicitColumnSpec kind Cell Time Value)
    (failure : FailurePolicy) (table : Table kind Cell) :
    (spec.alignedDecoder failure).decode? (AlignedColumns.ofRows table) =
      (spec.decoder failure).decode? table :=
  TableDecoder.toAlignedColumns_ofRows (spec.decoder failure) table

/-- Changing the `RowId` enumeration on a keyed table by a permutation `σ` reindexes
the decoded series by `σ`. -/
theorem decodeOrderedRows_comp {RowId : Type*} {n : Nat}
    (spec : ExplicitColumnSpec kind Cell Time Value)
    (σ : Fin n ≃ Fin n) (order : Fin n ≃ RowId) (rows : Rows RowId kind Cell) :
    spec.decodeOrderedRows (σ.trans order) rows =
      (spec.decodeOrderedRows order rows).map (Series.reindex σ) :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.decodeOrderedRows_comp spec σ order rows

/-- Pulling a table back along a schema `ColumnMap` agrees with pushing the column spec
forward along the map. -/
theorem decoder_pullTable {J Label : Type*} {source : I → Label} {target : J → Label}
    (map : ColumnMap source target) (labelKind : Label → Kind)
    (spec : ExplicitColumnSpec (labelKind ∘ source) Cell Time Value)
    (failure : FailurePolicy) :
    (spec.decoder failure).contramap (pullTable map labelKind) =
      (spec.pushAlongColumnMap map labelKind).decoder failure :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.explicit_decoder_pullTable map labelKind spec failure

/-- Post-decoding axes via `TableDecoder.bindAxes` equals composing the fallible cell
decoders directly inside `ExplicitColumnSpec`. -/
theorem bindAxes_decoder {T₁ T₂ V₁ V₂ : Type*}
    (spec : ExplicitColumnSpec kind Cell T₁ V₁)
    (ft : T₁ → Option T₂) (fv : V₁ → Option V₂) :
    (spec.decoder .rejectInvalid).bindAxes ft fv =
      ({ timeCol := spec.timeCol, valueCol := spec.valueCol,
         decodeTime := fun c => match spec.decodeTime c with | none => none | some t => ft t,
         decodeValue := fun c => match spec.decodeValue c with | none => none | some v => fv v
         : ExplicitColumnSpec kind Cell T₂ V₂ }).decoder .rejectInvalid :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.explicit_bindAxes_decoder spec ft fv

/-- Plugging a fallible timestamp decoder via `TableDecoder.bindTime` equals composing it
into `ExplicitColumnSpec.decodeTime`. -/
theorem bindTime_decoder {T₁ T₂ : Type*}
    (spec : ExplicitColumnSpec kind Cell T₁ Value) (ft : T₁ → Option T₂) :
    (spec.decoder .rejectInvalid).bindTime ft =
      ({ timeCol := spec.timeCol, valueCol := spec.valueCol,
         decodeTime := fun c => match spec.decodeTime c with | none => none | some t => ft t,
         decodeValue := spec.decodeValue
         : ExplicitColumnSpec kind Cell T₂ Value }).decoder .rejectInvalid := by
  have hval : (fun c => match spec.decodeValue c with | none => none | some v => some v) =
      spec.decodeValue := funext fun c => by cases spec.decodeValue c <;> rfl
  simpa [TableDecoder.bindTime, hval] using bindAxes_decoder spec ft some

/-- Total encode/decode roundtrip for an explicit-column table over any schema with
a row constructor `mkRow`. -/
theorem decode_encodeWith (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime : Time → Cell (kind spec.timeCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t, spec.decodeTime (encodeTime t) = some t)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeTime encodeValue mkRow ps) =
      some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.explicit_decode_encodeWith
    spec encodeTime encodeValue mkRow hTime hVal hDecTime hDecVal ps

/-- Fallible encode/decode roundtrip for range-checked or partial scalar encoders. -/
theorem decode_encodeWith? (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime? : Time → Option (Cell (kind spec.timeCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t tc, encodeTime? t = some tc → spec.decodeTime tc = some t)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? encodeTime? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.explicit_decode_encodeWith?
    spec encodeTime? encodeValue? mkRow hTime hVal hDecTime hDecVal ps table henc

/-- Package a total explicit-column encoder and decoder as a `TableCodec` (`Silmaril.Godel.Codec`). -/
def toCodec (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime : Time → Cell (kind spec.timeCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t, spec.decodeTime (encodeTime t) = some t)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v) :
    TableCodec (Table kind Cell) Time Value where
  encode := spec.encodeWith encodeTime encodeValue mkRow
  decode? := (spec.decoder .rejectInvalid).decode?
  decode_encode := spec.decode_encodeWith encodeTime encodeValue mkRow hTime hVal hDecTime hDecVal

/-- Build a canonical two-column `TableCodec` directly from two `Silmaril.Godel.Codec`s. -/
def canonicalCodec {TimeCell ValueCell : Type u}
    (timeCodec : Silmaril.Godel.Codec Time TimeCell)
    (valueCodec : Silmaril.Godel.Codec Value ValueCell) :
    TableCodec (Table (id : TwoCol → TwoCol) (twoColCell TimeCell ValueCell)) Time Value :=
  (canonical timeCodec.decode? valueCodec.decode?).toCodec
    timeCodec.encode valueCodec.encode mkTwoColRow
    (fun _ _ => rfl) (fun _ _ => rfl) timeCodec.decode_encode valueCodec.decode_encode

/-- Transport an explicit-column `TableCodec` from row tables to aligned columns. -/
def alignedCodec (spec : ExplicitColumnSpec kind Cell Time Value)
    (encodeTime : Time → Cell (kind spec.timeCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.timeCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTime : ∀ tc vc, mkRow tc vc spec.timeCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hDecTime : ∀ t, spec.decodeTime (encodeTime t) = some t)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v) :
    TableCodec (AlignedColumns kind Cell) Time Value :=
  (spec.toCodec encodeTime encodeValue mkRow hTime hVal hDecTime hDecVal).equivTable
    AlignedColumns.rowsEquiv

end ExplicitColumnSpec

/-! ## Scheme 2 (`ImplicitTimeSpec`) laws and codecs -/

namespace ImplicitTimeSpec

variable {I Kind Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

@[simp] theorem alignedDecoder_ofRows (spec : ImplicitTimeSpec kind Cell Time Value)
    (failure : FailurePolicy) (table : Table kind Cell) :
    (spec.alignedDecoder failure).decode? (AlignedColumns.ofRows table) =
      (spec.decoder failure).decode? table :=
  TableDecoder.toAlignedColumns_ofRows (spec.decoder failure) table

/-- Encoding into a value-only table and decoding recovers the exact values with timestamps
assigned by `spec.timeAt`. -/
theorem decode_encodeWith (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (hVal : ∀ vc, mkRow vc spec.valueCol = vc)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeValue mkRow ps) =
      some ⟨ps.1, ⟨fun i => ⟨spec.timeAt i.val, (ps.2.get i).value⟩⟩⟩ :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.implicit_decode_encodeWith
    spec encodeValue mkRow hVal hDecVal ps

/-- Lossless roundtrip for series whose timestamps match the implicit schedule. -/
theorem decode_encodeWith_of_matchesSchedule (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (hVal : ∀ vc, mkRow vc spec.valueCol = vc)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (ps : PackedSeries Time Value) (hSched : MatchesSchedule spec.timeAt ps) :
    (spec.decoder .rejectInvalid).decode? (spec.encodeWith encodeValue mkRow ps) = some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.implicit_decode_encodeWith_of_matchesSchedule
    spec encodeValue mkRow hVal hDecVal ps hSched

/-- Under `FailurePolicy.dropInvalid`, every surviving observation retains the schedule
timestamp of its original table position. -/
theorem dropInvalid_mem (spec : ImplicitTimeSpec kind Cell Time Value)
    (table : Table kind Cell) (o : Observation Time Value)
    (ho : o ∈ (decodeListDrop spec.decodeIndexedRow (indexedRows table)).toList) :
    ∃ i : Fin table.length,
      o.timestamp = spec.timeAt i.val ∧
      spec.decodeValue (table.get i spec.valueCol) = some o.value :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.implicit_dropInvalid_mem spec table o ho

/-- Every series strictly decoded by `ImplicitTimeSpec` satisfies `MatchesSchedule`. -/
theorem matchesSchedule_of_decode (spec : ImplicitTimeSpec kind Cell Time Value)
    (table : Table kind Cell) (ps : PackedSeries Time Value)
    (h : (spec.decoder .rejectInvalid).decode? table = some ps) :
    MatchesSchedule spec.timeAt ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.implicit_matchesSchedule_of_decode
    spec table ps h

/-- Lawful `Silmaril.Godel.Codec` on the subtype of series matching `spec.timeAt`. -/
def scheduledCodec (spec : ImplicitTimeSpec kind Cell Time Value)
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.valueCol) → Row kind Cell)
    (hVal : ∀ vc, mkRow vc spec.valueCol = vc)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v) :
    Silmaril.Godel.Codec
      {ps : PackedSeries Time Value // MatchesSchedule spec.timeAt ps}
      (Table kind Cell) where
  encode entry := spec.encodeWith encodeValue mkRow entry.val
  decode? table :=
    match h : (spec.decoder .rejectInvalid).decode? table with
    | none => none
    | some ps => some ⟨ps, spec.matchesSchedule_of_decode table ps h⟩
  decode_encode entry := by
    have h := spec.decode_encodeWith_of_matchesSchedule encodeValue mkRow hVal hDecVal
      entry.val entry.property
    split
    · next hnone => rw [h] at hnone; cases hnone
    · next ps hps => rw [h] at hps; cases hps; rfl

end ImplicitTimeSpec

/-! ## Scheme 3 (`TickIndexSpec`) laws -/

namespace TickIndexSpec

variable {I Kind Tick Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

/-- Tick-indexed decoding factors cleanly as explicit tick decoding followed by `mapTime`. -/
theorem decoder_eq_explicit_mapTime (spec : TickIndexSpec kind Cell Tick Time Value) :
    spec.decoder .rejectInvalid =
      ({ timeCol := spec.tickCol, valueCol := spec.valueCol,
         decodeTime := spec.decodeTick, decodeValue := spec.decodeValue
         : ExplicitColumnSpec kind Cell Tick Value }.decoder .rejectInvalid).mapTime spec.tickToTime :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.tick_decoder_eq_explicit_mapTime spec

/-- Fallible encode/decode roundtrip for tick-indexed tables. -/
theorem decode_encodeWith? (spec : TickIndexSpec kind Cell Tick Time Value)
    (timeToTick? : Time → Option Tick)
    (encodeTick? : Tick → Option (Cell (kind spec.tickCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.tickCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hTick : ∀ tc vc, mkRow tc vc spec.tickCol = tc)
    (hVal : ∀ tc vc, mkRow tc vc spec.valueCol = vc)
    (hInv : ∀ t k, timeToTick? t = some k → spec.tickToTime k = t)
    (hDecTick : ∀ k tc, encodeTick? k = some tc → spec.decodeTick tc = some k)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? timeToTick? encodeTick? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.tick_decode_encodeWith?
    spec timeToTick? encodeTick? encodeValue? mkRow hTick hVal hInv hDecTick hDecVal ps table henc

@[simp] theorem alignedDecoder_ofRows (spec : TickIndexSpec kind Cell Tick Time Value)
    (failure : FailurePolicy) (table : Table kind Cell) :
    (spec.alignedDecoder failure).decode? (AlignedColumns.ofRows table) =
      (spec.decoder failure).decode? table :=
  TableDecoder.toAlignedColumns_ofRows (spec.decoder failure) table

end TickIndexSpec

/-! ## Scheme 4 (`DeltaSpec`) laws and codecs -/

namespace DeltaSpec

variable {I Kind Delta Time Value : Type*} {kind : I → Kind} {Cell : Kind → Type*}

theorem decodeStrict_eq_decodeExact (spec : DeltaSpec kind Cell Delta Time Value)
    (table : Table kind Cell) :
    (spec.decoder .rejectInvalid).decode? table =
      (spec.decodeExact table).map PackedSeries.ofSeries :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.delta_decodeStrict_eq_decodeExact spec table

@[simp] theorem alignedDecoder_ofRows (spec : DeltaSpec kind Cell Delta Time Value)
    (failure : FailurePolicy) (table : Table kind Cell) :
    (spec.alignedDecoder failure).decode? (AlignedColumns.ofRows table) =
      (spec.decoder failure).decode? table :=
  TableDecoder.toAlignedColumns_ofRows (spec.decoder failure) table

/-- Unconditional encode/decode roundtrip for delta-encoded tables whenever `subTime` is a
right inverse of `addDelta` (for example, signed deltas in an additive group). -/
theorem decode_encodeWith (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d, spec.decodeDelta (encodeDelta d) = some d)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (hAddSub : ∀ prev curr, spec.addDelta prev (subTime curr prev) = curr)
    (ps : PackedSeries Time Value) :
    (spec.decoder .rejectInvalid).decode?
      (spec.encodeWith subTime encodeDelta encodeValue mkRow ps) = some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.delta_decode_encodeWith
    spec subTime encodeDelta encodeValue mkRow hDelta hVal hDecDelta hDecVal hAddSub ps

/-- Fallible encode/decode roundtrip for constrained deltas (such as nonnegative `Nat`
deltas or bounded `Int64` deltas). -/
theorem decode_encodeWith? (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime? : Time → Time → Option Delta)
    (encodeDelta? : Delta → Option (Cell (kind spec.deltaCol)))
    (encodeValue? : Value → Option (Cell (kind spec.valueCol)))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d dc, encodeDelta? d = some dc → spec.decodeDelta dc = some d)
    (hDecVal : ∀ v vc, encodeValue? v = some vc → spec.decodeValue vc = some v)
    (hAddSub : ∀ prev curr d, subTime? curr prev = some d → spec.addDelta prev d = curr)
    (ps : PackedSeries Time Value) (table : Table kind Cell)
    (henc : spec.encodeWith? subTime? encodeDelta? encodeValue? mkRow ps = some table) :
    (spec.decoder .rejectInvalid).decode? table = some ps :=
  Proofs.Data.TimeSeries.Relational.Encoding.Laws.delta_decode_encodeWith?
    spec subTime? encodeDelta? encodeValue? mkRow hDelta hVal hDecDelta hDecVal hAddSub ps table henc

/-- When every value cell decodes cleanly, `.dropInvalid` agrees with `.rejectInvalid`. -/
theorem dropInvalid_eq_strict_of_all_some (spec : DeltaSpec kind Cell Delta Time Value)
    (table : Table kind Cell)
    (hVals : ∀ r ∈ table, (spec.decodeValue (r spec.valueCol)).isSome = true) :
    (spec.decoder .dropInvalid).decode? table = (spec.decoder .rejectInvalid).decode? table := by
  change (spec.decodeListDropValuesAux spec.origin table).map PackedSeries.ofList =
    (spec.decodeListStrictAux spec.origin table).map PackedSeries.ofList
  rw [Proofs.Data.TimeSeries.Relational.Encoding.Laws.delta_dropValues_eq_strict_of_all_some
    spec spec.origin table hVals]

/-- Package a total delta encoder and decoder as a `TableCodec` (`Silmaril.Godel.Codec`). -/
def toCodec (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d, spec.decodeDelta (encodeDelta d) = some d)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (hAddSub : ∀ prev curr, spec.addDelta prev (subTime curr prev) = curr) :
    TableCodec (Table kind Cell) Time Value where
  encode := spec.encodeWith subTime encodeDelta encodeValue mkRow
  decode? := (spec.decoder .rejectInvalid).decode?
  decode_encode := spec.decode_encodeWith subTime encodeDelta encodeValue mkRow
    hDelta hVal hDecDelta hDecVal hAddSub

/-- Transport a delta-encoded `TableCodec` from row tables to aligned columns. -/
def alignedCodec (spec : DeltaSpec kind Cell Delta Time Value)
    (subTime : Time → Time → Delta)
    (encodeDelta : Delta → Cell (kind spec.deltaCol))
    (encodeValue : Value → Cell (kind spec.valueCol))
    (mkRow : Cell (kind spec.deltaCol) → Cell (kind spec.valueCol) → Row kind Cell)
    (hDelta : ∀ dc vc, mkRow dc vc spec.deltaCol = dc)
    (hVal : ∀ dc vc, mkRow dc vc spec.valueCol = vc)
    (hDecDelta : ∀ d, spec.decodeDelta (encodeDelta d) = some d)
    (hDecVal : ∀ v, spec.decodeValue (encodeValue v) = some v)
    (hAddSub : ∀ prev curr, spec.addDelta prev (subTime curr prev) = curr) :
    TableCodec (AlignedColumns kind Cell) Time Value :=
  (spec.toCodec subTime encodeDelta encodeValue mkRow
    hDelta hVal hDecDelta hDecVal hAddSub).equivTable AlignedColumns.rowsEquiv

end DeltaSpec

end Relational.Encoding

end Silmaril.Data.TimeSeries
