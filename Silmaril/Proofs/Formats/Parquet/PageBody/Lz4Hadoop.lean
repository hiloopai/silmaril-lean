module

public import Silmaril.Formats.Parquet.PageBody.Defs
import Silmaril.Formats.Compression.Lz4Hadoop.Thms
public import Silmaril.Formats.Compression.Lz4Hadoop.Vectors
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Compression.Lz4Hadoop.Vectors

/-- A codec-5 reader success at exact stored and expanded sizes is a `CodecSlice` under codec 5. -/
theorem lz4Hadoop_slice {budget compressed uncompressed : Nat} {input output : List UInt8}
    (read : Lz4Hadoop.decode budget input = .ok output) (stored : input.length = compressed)
    (expanded : output.length = uncompressed) :
    CodecSlice Payload.Codec.lz4.id compressed uncompressed input output :=
  ⟨stored, expanded, .lz4, rfl, (Lz4Hadoop.decode_sound read).1⟩

private def decodesTo (stored out : List UInt8) : Bool :=
  match Lz4Hadoop.decode out.length stored with
  | .ok result => decide (result = out)
  | .error _ => false

private theorem c0_decodes : Lz4Hadoop.decode 3 dataC0 = .ok plainC0 := by
  have check : decodesTo dataC0 plainC0 = true := by decide +kernel
  unfold decodesTo at check
  split at check
  · rename_i result decoded
    have same : result = plainC0 := of_decide_eq_true check
    subst same
    exact decoded
  · exact absurd check Bool.false_ne_true

/-- The exact V1 data page body of column `c0` in apache/parquet-testing
`hadoop_lz4_compressed.parquet` (parquet-mr 1.10.1; compressed size 12,
uncompressed size 3) satisfies the page-body relation under codec 5. -/
theorem parquetMr_c0_v1 (definitionEncoding repetitionEncoding : Int) :
    Holds Payload.Codec.lz4.id ⟨12, 3⟩ (.v1 definitionEncoding repetitionEncoding) dataC0
      (.v1 plainC0) :=
  ⟨⟨_, _, rfl⟩, lz4Hadoop_slice c0_decodes rfl rfl⟩

end Silmaril.Proofs.Formats.Parquet.PageBody
