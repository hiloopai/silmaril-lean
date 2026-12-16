module

import Silmaril.Formats.Compression.Gzip.Wire.Thms
meta import Silmaril.Formats.Compression.Gzip.Wire.Thms

namespace Silmaril.Formats.Compression.Gzip.Wire.Examples

private def named : ByteArray := ⟨#[
  31, 139, 8, 8, 120, 86, 52, 18, 2, 255, 97, 0, 75, 76, 74, 6, 0, 194, 65, 36,
  53, 3, 0, 0, 0 ]⟩

private def allFlags : ByteArray := ⟨#[
  31, 139, 8, 31, 120, 86, 52, 18, 2, 255, 6, 0, 120, 121, 2, 0, 112, 113, 97, 0,
  104, 105, 0, 61, 115, 75, 76, 74, 6, 0, 194, 65, 36, 53, 3, 0, 0, 0 ]⟩

#guard (member? named 5).any fun m =>
  m.header.name == some [97] && m.xlen.isNone && m.hcrc.isNone && m.payload.start == 12

#guard (member? allFlags 5).any fun m =>
  Blob.bytes m.fixed == allFlags.extract 0 10 && m.fixed.mtime == 0x12345678 &&
  m.header.text && m.header.comment == some [104,105] && m.xlen == some 6 &&
  m.hcrc == some 0x733d && m.payload.start == 25 && m.payload.stop == 30 &&
  m.trailer.crc32 == 0x352441c2 && m.trailer.isize == 3 &&
  Blob.bytes m.trailer == allFlags.extract 30 38 &&
  (m.header.extra.bind subfields?).any fun xs =>
    xs.length == 1 && xs.head?.any fun x =>
      Blob.bytes x.header == allFlags.extract 12 16 && x.data == "pq".toUTF8

#guard [named, allFlags].all fun b =>
  (List.range b.size).all fun n => (member? (b.extract 0 n) 5).isNone

#guard (member? allFlags 4).isNone && (member? allFlags 6).isNone
#guard (member? (named.set! 11 1) 5).isNone
#guard [(0,0), (2,7), (3,0xff), (11,1), (22,1), (23,0)].all fun (pos, value) =>
  (member? (allFlags.set! pos value) 5).isNone
#guard (subfields? [120,121,2,0,112]).isNone
#guard (member? (named.set! 17 0) 5).isSome
#guard (layoutIn ScalarABI.Target.i386SysV FixedHeader).toPair == (10, 1)

end Silmaril.Formats.Compression.Gzip.Wire.Examples
