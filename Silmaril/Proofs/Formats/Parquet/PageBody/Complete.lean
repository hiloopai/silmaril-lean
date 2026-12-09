module

public import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
public import Silmaril.Formats.Parquet.PageBody.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem bodyWith_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8}
    {e : Expanded} (admits : BodyAdmits admit limits codecId sizes version)
    (h : HoldsWith t codecId sizes version stored e) :
    bodyWith C limits codecId sizes version stored = .ok e := by
  cases e with
  | v1 body =>
    obtain ⟨⟨de, re, rfl⟩, slice⟩ := h
    have hdec : C.decode (limits.payloadBounds sizes 0) codecId stored = .ok body :=
      complete _ _ _ _ admits (by simpa [ScalarPage.Limits.payloadBounds] using slice)
    simp [bodyWith, hdec, Except.map, Except.mapError]
  | v2 levels values =>
    obtain ⟨n, r, rb, db, ic, rfl, h1, h2, hlev, enc, hst, slice⟩ := h
    have hlen : stored.length = sizes.compressed := by
      rw [hst, List.length_append, hlev, slice.1]; omega
    have hdrop : stored.drop (rb + db) = enc := by rw [hst, ← hlev, List.drop_left]
    have htake : stored.take (rb + db) = levels := by rw [hst, ← hlev, List.take_left]
    have hdec : C.decode (limits.payloadBounds sizes (rb + db)) (ScalarPage.v2Codec codecId ic)
        (stored.drop (rb + db)) = .ok values := by
      rw [hdrop]
      exact complete _ _ _ _ admits (by simpa [ScalarPage.Limits.payloadBounds] using slice)
    have g1 : ¬ (sizes.compressed < rb + db ∨ sizes.uncompressed < rb + db) := by omega
    have g2 : ¬ stored.length ≠ sizes.compressed := by omega
    simp only [bodyWith, g1, g2, ↓reduceIte, hdec, Except.map, Except.mapError, htake]

theorem payload_completeOn : payload.CompleteOn payloadAdmits := by
  intro bounds codecId input out ⟨hid, hc, ho⟩ slice
  obtain ⟨len, outlen, codec, hof, ex⟩ := sliceWith_table_iff.mp slice
  have hcomplete : Complete codec ∧ codec.id = codecId := by
    rcases hid with rfl | rfl <;> simp only [Payload.Codec.ofId, Option.some.injEq] at hof <;> subst hof <;>
      exact ⟨trivial, rfl⟩
  obtain ⟨cc, cid⟩ := hcomplete
  show Payload.decode bounds codecId input = .ok out
  rw [← cid]
  exact (decode_specified_iff cc).mpr ⟨ex, len, hc, outlen, ho⟩

end Silmaril.Proofs.Formats.Parquet.PageBody.Complete
