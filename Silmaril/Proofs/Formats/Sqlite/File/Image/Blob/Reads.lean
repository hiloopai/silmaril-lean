module
public import Silmaril.Formats.Sqlite.File.Image.Blob.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.File.Image.Blob
open Silmaril.Formats.Sqlite.File

theorem slice (v : View) (s : Span) (h : s.Fits v.length) :
    Silmaril.Blob.ReadBoth (Silmaril.Blob.segment s) v (v.sliceBytes s h) := by
  rw [Silmaril.Blob.readBoth_segment_iff, Silmaril.Blob.segment?,
    ite_eq_left (show s.Fits (Silmaril.Blob.bytes v).size by
      rw [Silmaril.Blob.bytes_size]; exact h)]
  change some ((v.source.data.extract _ _).extract _ _) = some (v.source.data.extract _ _)
  rw [ByteArray.extract_extract, min_eq_left (Nat.add_le_add_left h _)]
  simp only [Span.stop, Nat.add_assoc]

end Silmaril.Proofs.Formats.Sqlite.File.Image.Blob
