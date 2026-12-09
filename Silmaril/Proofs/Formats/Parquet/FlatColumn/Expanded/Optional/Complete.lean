module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded

theorem readOptionalV2_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {sizes : ScalarPage.Sizes} {counts : V2Counts} {isCompressed : Option Bool}
    {stored : List UInt8} {slots : List (Option Int32)}
    (admits : admit (limits.payloadBounds sizes (counts.repetitionBytes + counts.definitionBytes))
      (ScalarPage.v2Codec codecId isCompressed))
    (h : OptionalV2PageWith t codecId sizes counts isCompressed stored slots) :
    readOptionalV2 C limits codecId sizes counts isCompressed stored = .ok slots := by
  obtain ⟨levels, values, holds, opt⟩ := h
  have body := bodyWith_complete (version := counts.version isCompressed) complete admits holds
  have check := (checkOptional_iff counts levels values slots).mpr opt
  unfold readOptionalV2
  rw [body]
  simp only [check]

theorem payloadAdmits_of_fits {limits : ScalarPage.Limits} {sizes : ScalarPage.Sizes} {levelBytes : Nat}
    {codecId : Int} (fits : Fits limits sizes) (codec : codecId = 0 ∨ codecId = 7) :
    payloadAdmits (limits.payloadBounds sizes levelBytes) codecId := by
  obtain ⟨hc, hu⟩ := fits
  exact ⟨codec, by simp only [ScalarPage.Limits.payloadBounds]; omega,
    by simp only [ScalarPage.Limits.payloadBounds]; omega⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Complete
