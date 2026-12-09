module

public import Silmaril.Formats.Compression.Lossless.Codecs.Defs
import Silmaril.Formats.Compression.Lossless.Lawful.Thms
import Silmaril.Formats.Compression.DeflateSpec.Thms
import Silmaril.Formats.Compression.ContainerSpec.Thms
import Silmaril.Formats.Compression.Lz4Hadoop.Thms
import Silmaril.Formats.Compression.Lz4Raw.Thms
import Silmaril.Formats.Compression.Snappy.Wire.Thms
import Silmaril.Formats.Compression.Zstd.Format.Thms
import Silmaril.Formats.Compression.Gzip.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Codecs

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Codecs

theorem identity_lawful : identity.Lawful := fun h h' => h.trans h'.symm

theorem deflate_lawful : deflate.Lawful := fun h h' => (DeflateSpec.Stream.functional h h').1

theorem gzipFile_lawful : gzipFile.Lawful := by
  intro plain plain' stored h h'
  have a := ContainerSpec.gzipDecompress_iff.mpr h
  have b := ContainerSpec.gzipDecompress_iff.mpr h'
  rw [a] at b
  have := congrArg ByteArray.data (Option.some.inj b)
  simpa using this

theorem lz4Hadoop_lawful : lz4Hadoop.Lawful := by
  intro plain plain' stored h h'
  have a := Lz4Hadoop.decode_complete (budget := plain.length + plain'.length) h (by omega)
  have b := Lz4Hadoop.decode_complete (budget := plain.length + plain'.length) h' (by omega)
  rw [a] at b
  exact Except.ok.inj b

theorem lz4Hadoop_sound (budget : Nat) :
    (Run.ofFunction (Lz4Hadoop.decode budget)).DecodeSound lz4Hadoop :=
  fun _ _ h => (Lz4Hadoop.decode_sound h).1

theorem lz4Raw_sound (bounds : Lz4Raw.Bounds) :
    (Run.ofFunction (Lz4Raw.decode bounds)).DecodeSound lz4Raw := by
  intro stored plain h
  obtain ⟨block, wire, denotes, _⟩ := Lz4Raw.decode_eq_ok_iff.mp h
  exact ⟨block, wire, denotes⟩

theorem snappy_sound (limit : Nat) :
    (Run.ofFunction (Snappy.decode limit)).DecodeSound snappy :=
  fun _ _ h => (Snappy.Wire.decode_decodes h).1

theorem zstdOneFrame_sound {limits : Zstd.CheckedFrame.Huffman.Limits} (tree : limits.tree = Zstd.Format.rfcTree) :
    (Run.ofFunction (Zstd.CheckedFrame.Huffman.decode limits)).DecodeSound zstdOneFrame := by
  intro stored plain h
  obtain ⟨header, admitted, _⟩ := Zstd.Format.decode_decodes tree h
  exact Zstd.Format.admitted_decodes admitted

theorem gzip_encoder_sound :
    (Run.ofFunction (ε := Unit) (fun plain => .ok (Gzip.encoder plain))).EncodeSound gzipFile := by
  intro plain stored h
  have same : stored = Gzip.encoder plain := (Except.ok.inj h).symm
  subst same
  have round := Gzip.roundTrip plain []
  rw [List.append_nil, ← Gzip.member_eq_decoder] at round
  obtain ⟨header, member⟩ := ContainerSpec.gzipMember_iff.mp round
  exact .last member

theorem gzip_lossless {decode : Impl Unit} (sound : decode.DecodeSound gzipFile)
    {plain plain' : List UInt8} (decoded : decode (Gzip.encoder plain) (.ok plain')) : plain' = plain :=
  lossless (R := gzipFile) (encode := Run.ofFunction (ε := Unit) (fun plain => .ok (Gzip.encoder plain)))
    gzipFile_lawful gzip_encoder_sound sound rfl decoded

end Silmaril.Proofs.Formats.Compression.Lossless.Codecs
