module

public import Silmaril.Formats.Parquet.PageBody.Defs
import Silmaril.Formats.Parquet.Payload.Thms
import Silmaril.Formats.Compression.ContainerSpec.Thms
import Silmaril.Formats.Compression.Gzip.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

/-- The payload decoder's GZIP path is the single-member profile: a success
is one RFC 1952 member covering the whole slice. -/
theorem decode_gzip_member {bounds : Payload.Bounds} {input out : List UInt8}
    (read : Payload.decode bounds Payload.Codec.gzip.id input = .ok out) :
    ∃ header, ContainerSpec.GzipMember input header out [] := by
  obtain ⟨codec, found, decodes, _⟩ := Payload.decode_sound read
  cases Option.some.inj found
  cases decodes with
  | gzip member =>
    rw [← Gzip.member_eq_decoder] at member
    exact ContainerSpec.gzipMember_iff.mp member

/-- GNU gzip's `hello` member: the existing kernel-checked decoder vector, as
the specified page-body codec relation. -/
theorem gzip_gnu_hello :
    Expands .gzip [0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0xcb, 0x48, 0xcd, 0xc9,
      0xc9, 0x07, 0x00, 0x86, 0xa6, 0x10, 0x36, 0x05, 0x00, 0x00, 0x00] [0x68, 0x65, 0x6c, 0x6c, 0x6f] :=
  ContainerSpec.gzipDecompress_iff.mp Gzip.decompress_gnu

end Silmaril.Proofs.Formats.Parquet.PageBody
