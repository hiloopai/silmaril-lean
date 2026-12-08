module

public import Silmaril.Formats.Parquet.WholeFile.CodecCollection.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
public import Silmaril.Formats.Parquet.PageBody.Thms
public import Silmaril.Formats.Parquet.ScalarPage.Thms
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.CodecCollection

open Silmaril.Relational
open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

theorem specified_zero : ∀ codec, Payload.Codec.ofId 0 = some codec → Specified codec := by
  intro codec h
  simp only [Payload.Codec.ofId, Option.some.injEq] at h
  subst h
  trivial

theorem byteArray_page {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {source : Silmaril.Formats.Bytes} {frame : Page.Frame} {slots : List (Option Silmaril.Formats.Bytes)}
    (codec : metadata.codec = 0)
    (wire : FlatColumn.CallbackWire (decodeByteArray limits layout) leaf metadata source frame slots) :
    ∃ sizes version expanded,
      HoldsWith t 0 sizes version (FlatColumn.frameBody source frame).toList expanded := by
  obtain ⟨params, expanded, _, holds, _⟩ :=
    byteArray_decodePage_holds (limits := limits.byteArray) wire.1 (codec ▸ specified_zero)
  rw [codec] at holds
  exact ⟨_, _, _, holdsWith_of_holds_zero admits holds⟩

theorem int32PageParameters_codec {field : FlatScan.Field} {header : Page.Header} {params : ScalarPage.Parameters}
    (h : FlatScan.int32PageParameters field header = some params) : params.codec = 0 := by
  unfold FlatScan.int32PageParameters at h
  cases hk : header.kind <;> simp [hk] at h <;> rw [← h]

theorem decodeInt32Page_holds {L : ScalarPage.Limits} {field : FlatScan.Field} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option Int32)}
    (h : FlatScan.decodeInt32Page L field header body = .ok slots) :
    ∃ sizes version expanded, Holds 0 sizes version body.toList expanded := by
  unfold FlatScan.decodeInt32Page at h
  cases hp : FlatScan.int32PageParameters field header with
  | none => simp [hp] at h
  | some params =>
    simp only [hp] at h
    cases hd : ScalarPage.decode .int32 params L body with
    | error e => simp [hd, Except.mapError] at h
    | ok out =>
      obtain ⟨page, _, prepared, _⟩ := ScalarPage.decode_sound hd
      obtain ⟨_, _, pwire⟩ := ScalarPage.prepare_sound prepared
      have codec : params.codec = 0 := int32PageParameters_codec hp
      have spec : ∀ c, Payload.Codec.ofId params.codec = some c → Specified c := codec ▸ specified_zero
      cases hv : params.version with
      | v1 de re =>
        obtain ⟨_, _, holds, _⟩ := prepared_v1_holds hv pwire spec
        rw [codec] at holds
        exact ⟨_, _, _, holds⟩
      | v2 n r rb db ic =>
        obtain ⟨_, holds, _⟩ := prepared_v2_holds hv pwire spec
        rw [codec] at holds
        exact ⟨_, _, _, holds⟩

theorem int32_page {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {source : Silmaril.Formats.Bytes} {frame : Page.Frame} {slots : List (Option Int32)}
    (wire : FlatColumn.CallbackWire (decodeInt32 limits layout) leaf metadata source frame slots) :
    ∃ sizes version expanded,
      HoldsWith t 0 sizes version (FlatColumn.frameBody source frame).toList expanded := by
  have decoded := wire.1
  simp only [decodeInt32] at decoded
  obtain ⟨_, _, _, holds⟩ : ∃ sizes version expanded, Holds 0 sizes version (FlatColumn.frameBody source frame).toList expanded := by
    split at decoded <;> exact decodeInt32Page_holds decoded
  exact ⟨_, _, _, holdsWith_of_holds_zero admits holds⟩

theorem forall_mem_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ a ∈ l, ∃ b, R a b
  | [], [], .nil, _, h => by cases h
  | _ :: _, _ :: _, .cons hab rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, hab⟩
    · exact forall_mem_of_forall₂ rest a h

theorem columnWire_pagesWith {t : Lossless.Table Lossless.Bytes Int} {snapshot : Snapshot.Checked}
    {selection : FlatColumn.Selection} {α ε : Type} {binding : FlatColumn.Binding snapshot selection}
    {limits : FlatColumn.Limits} {decode : FlatColumn.DecodePage α ε} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option α)}
    (page : ∀ (metadata : Footer.ColumnMetadata) (frame : Page.Frame) (s : List (Option α)), metadata.codec = 0 →
      FlatColumn.CallbackWire decode binding.leaf metadata snapshot.bytes frame s →
      ∃ sizes version expanded,
        HoldsWith t 0 sizes version (FlatColumn.frameBody snapshot.bytes frame).toList expanded)
    (wire : FlatColumn.ColumnWire binding limits decode index group slots) :
    WholeFile.ColumnPagesWith t snapshot binding.columnOrdinal limits.framing group := by
  obtain ⟨column, chunk, frames, pages, _, hcol, _, _, _, hcodec, hspan, hread, _, hall, _, _⟩ := wire
  refine ⟨column, chunk, frames, hcol, hcodec, hspan, hread, fun frame mem => ?_⟩
  obtain ⟨s, cw⟩ := forall_mem_of_forall₂ hall frame mem
  exact page _ _ _ hcodec cw

theorem groupWire_pagesWith {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {int32 byteArray : Field} {checked : Checked int32 byteArray} {limits : Limits} {index : Nat}
    {rows : List Row} (wire : GroupWire checked limits index rows) :
    ∃ group, WholeFile.ColumnPagesWith t checked.snapshot checked.int32Binding.columnOrdinal
        limits.column.framing group ∧
      WholeFile.ColumnPagesWith t checked.snapshot checked.byteArrayBinding.columnOrdinal
        limits.column.framing group := by
  obtain ⟨group, _, _, w1, w2, _⟩ := wire
  exact ⟨group, columnWire_pagesWith (fun _ _ _ _ cw => int32_page admits cw) w1,
    columnWire_pagesWith (fun _ _ _ codec cw => byteArray_page admits codec cw) w2⟩

theorem valid_pagesWith {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {bytes : Silmaril.Formats.Bytes} {observed : Scan.Observation String WholeFile.Value}
    (h : WholeFile.valid bytes observed) :
    ∃ (limits : Limits) (derivation : WholeFile.Derivation limits),
      derivation.bytes = bytes ∧ WholeFile.observation derivation.int32 derivation.byteArray derivation.groups = observed ∧
      ∀ index, index < derivation.checked.snapshot.groupCount → ∃ group,
        WholeFile.ColumnPagesWith t derivation.checked.snapshot derivation.checked.int32Binding.columnOrdinal
          limits.column.framing group ∧
        WholeFile.ColumnPagesWith t derivation.checked.snapshot derivation.checked.byteArrayBinding.columnOrdinal
          limits.column.framing group := by
  obtain ⟨limits, derivation, hb, ho⟩ := h
  refine ⟨limits, derivation, hb, ho, fun index lt => ?_⟩
  obtain ⟨rows, _, gw⟩ := derivation.groupWire index lt
  exact groupWire_pagesWith admits gw

end Silmaril.Proofs.Formats.Parquet.WholeFile.CodecCollection
