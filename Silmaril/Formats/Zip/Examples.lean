module

import Silmaril.Formats.Zip.Thms
meta import Silmaril.Formats.Zip.Thms

namespace Silmaril.Formats.Zip.Examples

private def classic : ByteArray := ⟨#[
  80, 75, 3, 4, 20, 0, 0, 0, 0, 0, 0, 0, 33, 0, 194, 65, 36, 53, 3, 0,
  0, 0, 3, 0, 0, 0, 1, 0, 6, 0, 97, 254, 202, 2, 0, 52, 18, 97, 98, 99,
  80, 75, 3, 4, 20, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 98, 80, 75, 1, 2, 20, 3, 20, 0, 0,
  0, 0, 0, 0, 0, 33, 0, 194, 65, 36, 53, 3, 0, 0, 0, 3, 0, 0, 0, 1,
  0, 6, 0, 5, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 97, 254, 202,
  2, 0, 52, 18, 101, 110, 116, 114, 121, 80, 75, 1, 2, 20, 3, 20, 0, 0, 0, 0,
  0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 1, 40, 0, 0, 0, 98, 80, 75, 5, 6,
  0, 0, 0, 0, 2, 0, 2, 0, 105, 0, 0, 0, 71, 0, 0, 0, 7, 0, 97, 114,
  99, 104, 105, 118, 101 ]⟩

private def stream32 : ByteArray := ⟨#[
  80, 75, 3, 4, 20, 0, 8, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 6, 0, 97, 254, 202, 2, 0, 52, 18, 97, 98, 99,
  80, 75, 7, 8, 194, 65, 36, 53, 3, 0, 0, 0, 3, 0, 0, 0, 80, 75, 1, 2,
  20, 3, 20, 0, 8, 0, 0, 0, 0, 0, 33, 0, 194, 65, 36, 53, 3, 0, 0, 0,
  3, 0, 0, 0, 1, 0, 6, 0, 5, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0,
  0, 0, 97, 254, 202, 2, 0, 52, 18, 101, 110, 116, 114, 121, 80, 75, 5, 6, 0, 0,
  0, 0, 1, 0, 1, 0, 58, 0, 0, 0, 56, 0, 0, 0, 7, 0, 97, 114, 99, 104,
  105, 118, 101 ]⟩

private def stream64 : ByteArray := ⟨#[
  80, 75, 3, 4, 45, 0, 8, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 255, 255,
  255, 255, 255, 255, 255, 255, 1, 0, 26, 0, 97, 254, 202, 2, 0, 52, 18, 1, 0, 16,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 98, 99,
  80, 75, 7, 8, 194, 65, 36, 53, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0,
  0, 0, 0, 0, 80, 75, 1, 2, 45, 3, 45, 0, 8, 0, 0, 0, 0, 0, 33, 0,
  194, 65, 36, 53, 255, 255, 255, 255, 255, 255, 255, 255, 1, 0, 26, 0, 5, 0, 0, 0,
  0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 97, 1, 0, 16, 0, 3, 0, 0, 0, 0,
  0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 254, 202, 2, 0, 52, 18, 101, 110, 116,
  114, 121, 80, 75, 6, 6, 44, 0, 0, 0, 0, 0, 0, 0, 45, 0, 45, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 80, 75,
  6, 7, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 80, 75,
  5, 6, 0, 0, 0, 0, 1, 0, 1, 0, 78, 0, 0, 0, 84, 0, 0, 0, 7, 0,
  97, 114, 99, 104, 105, 118, 101 ]⟩

private def libarchive64 : ByteArray := ⟨#[
  80, 75, 3, 4, 45, 0, 8, 0, 8, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 11, 0, 24, 0, 97, 114, 99, 104, 105, 118, 101, 46, 116, 120,
  116, 117, 120, 11, 0, 1, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 85, 84, 5, 0,
  1, 0, 0, 0, 0, 75, 76, 74, 78, 1, 0, 80, 75, 7, 8, 17, 205, 130, 237, 6,
  0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 80, 75, 1, 2, 45,
  3, 45, 0, 8, 0, 8, 0, 0, 0, 33, 0, 17, 205, 130, 237, 6, 0, 0, 0, 4,
  0, 0, 0, 11, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 129, 0, 0, 0,
  0, 97, 114, 99, 104, 105, 118, 101, 46, 116, 120, 116, 117, 120, 11, 0, 1, 4, 0, 0,
  0, 0, 4, 0, 0, 0, 0, 85, 84, 5, 0, 1, 0, 0, 0, 0, 80, 75, 6, 6,
  44, 0, 0, 0, 0, 0, 0, 0, 45, 0, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 81, 0, 0, 0,
  0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 80, 75, 6, 7, 0, 0, 0, 0,
  176, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 80, 75, 5, 6, 0, 0, 0, 0,
  1, 0, 1, 0, 81, 0, 0, 0, 95, 0, 0, 0, 0, 0 ]⟩

#guard (archive? classic).any fun a =>
  a.tail.count == 2 && a.tail.comment == "archive".toUTF8 && a.tail.wide.isNone &&
  a.entries.head?.any fun e =>
    e.central.name == "a".toUTF8 && e.central.comment == "entry".toUTF8 &&
    e.descriptor.isNone && e.payload.start == 37 && e.payload.stop == 40 &&
    Blob.bytes e.header == classic.extract 0 30 &&
    Blob.bytes e.central.header == classic.extract 71 117 &&
    e.extras.any fun x => x.header.id == 0xcafe && x.data.data == #[0x34,0x12]

#guard (archive? stream32).any fun a =>
  a.entries.head?.any fun e => e.descriptor.any fun d =>
    d.bytes == stream32.extract 40 56 && d.values == (0x352441c2,3,3)

#guard (archive? stream64).any fun a =>
  a.tail.wide.any (fun w => w.locator.endOffset == 162 && w.record.directoryOffset == 84) &&
  a.entries.head?.any fun e =>
    e.central.header.wideSizes && e.central.resolved.sizes.uncompressedSize == 3 &&
    e.descriptor.any fun d => d.bytes == stream64.extract 60 84

#guard (archive? libarchive64).any fun a =>
  a.tail.wide.isSome && a.entries.head?.any fun e =>
    !e.central.header.wideSizes && e.header.compressedSize == 0 &&
    e.payload.start == 65 && e.payload.stop == 71 &&
    e.descriptor.any fun d =>
      d.bytes == libarchive64.extract 71 95 && d.values == (0xed82cd11,6,4)

#guard (archive? libarchive64).any fun a => a.entries.head?.any fun e =>
  let bare := libarchive64.extract 0 71 ++ libarchive64.extract 75 95
  (Entry.read? bare 91 91 e.central).any (fun x => x.descriptor.any (·.bytes.size == 20)) &&
  (Entry.read? bare 91 90 e.central).isNone

#guard [71,75,83,91].all fun pos => (archive? (libarchive64.set! pos 255)).isNone

#guard (archive? stream64).any fun a => a.entries.head?.any fun e =>
  let narrow := stream64.extract 0 60 ++ stream32.extract 40 56
  (Entry.read? narrow 76 76 e.central).isNone

private def maximumCount : ByteArray :=
  (List.range 4).foldl (fun b i => b.set! (176 + 8 + i) 255) classic

#guard (Tail.read? maximumCount 176).any fun t => t.wide.isNone && t.count == 65535
#guard (archive? maximumCount).isNone

private def reversed : ByteArray :=
  classic.extract 0 71 ++ classic.extract 129 176 ++ classic.extract 71 129 ++ classic.extract 176 205

#guard (archive? reversed).any fun a =>
  a.directory.entries[0]?.any (·.name == "b".toUTF8) &&
    a.entries.head?.any (·.central.name == "a".toUTF8)

private def unsigned32 : ByteArray :=
  (stream32.extract 0 40 ++ stream32.extract 44 143).set! (110 + 16) 52

#guard (archive? unsigned32).any fun a =>
  a.entries.head?.any fun e => e.descriptor.any (·.bytes.size == 12)

#guard (Descriptor.read? true (stream64.extract 64 84)).any (·.values == (0x352441c2,3,3))
#guard (Descriptor.read? false (stream32.extract 40 52)).any (·.values.1 == 0x08074b50)
#guard (Descriptor.read? false (stream64.extract 64 84)).isNone

#guard [classic, stream32, stream64, libarchive64].all fun b =>
  (List.range b.size).all fun n => (archive? (b.extract 0 n)).isNone

#guard [(0,0), (6,1), (14,1), (26,255), (28,255), (30,98), (33,3),
    (71,0), (71+34,1), (129+42,0), (129+42,39), (129+42,41),
    (176+8,1), (176+12,0), (176+20,6)].all fun (pos, value) =>
  (archive? (classic.set! pos value)).isNone

#guard [(40,0), (44,0), (48,4), (52,4)].all fun (pos, value) =>
  (archive? (stream32.set! pos value)).isNone

#guard [(37,2), (39,15), (60,0), (75,1), (131,2), (133,15), (150,128),
    (162,0), (166,43), (166,45), (210,85), (218,0), (233,255), (234,2),
    (238+16,85)].all fun (pos, value) => (archive? (stream64.set! pos value)).isNone

#guard (archive? (classic ++ "x".toUTF8)).isNone
#guard (archive? (classic.set! 37 0)).isSome

private def extended64 : ByteArray :=
  (stream64.extract 0 218).set! 166 51 ++ ⟨#[0xfe,0xca,1,0,0,0,42]⟩ ++
    stream64.extract 218 stream64.size

#guard (archive? extended64).any fun a => a.tail.wide.any fun w =>
  w.extensions[0]?.any fun x => x.header.id == 0xcafe && x.data.data == #[42]
#guard (archive? (extended64.set! 220 2)).isNone

private def saturated64 : ByteArray :=
  (List.range 12).foldl (fun b i => b.set! (238 + 8 + i) 255) stream64

#guard (archive? saturated64).isSome
#guard (archive? ((saturated64.set! 193 255).set! 201 255)).isNone

private def empty : ByteArray := Blob.bytes (EndRecord.mk 0x06054b50 0 0 0 0 0 0 0)
#guard (archive? empty).isSome
#guard (archive? (empty.set! 20 22 ++ empty)).any (·.tail.comment == empty)
#guard (archive? ((classic.set! 7 8).set! (71+9) 8)).any fun a =>
  a.entries.head?.any (fun e => Flags.utf8 e.header.flags)
#guard (archive? ((classic.set! 6 1).set! (71+8) 1)).isNone

private def field (id : UInt16) (xs : Array UInt8) : Extra := ⟨⟨id, xs.size.toUInt16⟩, ⟨xs⟩⟩
private def offsetOnly := field 1 #[1,2,3,4,5,6,7,8]

#guard (CentralHeader.read? (classic.extract 71 117)).any fun h =>
  let wide := { h with localOffset := 0xffffffff }
  (wide.resolve? #[offsetOnly]).any (·.localOffset == 0x0807060504030201) &&
  (wide.resolve? #[offsetOnly, offsetOnly]).isNone &&
  (wide.resolve? #[]).isNone && (h.resolve? #[offsetOnly]).isNone

#guard ((field 0x5455 #[7,1,2,3,4]).timestamps? true).any (·.modified == some 0x04030201)
#guard ((field 0x5455 #[7,1,2,3,4]).timestamps? false).isNone
#guard ((field 0x7075 #[1,1,2,3,4,97]).unicode?).any (·.2 == "a".toUTF8)
#guard ((field 0x6375 #[2,1,2,3,4,97]).unicode?).isNone
#guard ((field 0x7875 #[1,2,1,2,1,3]).unixIds?).any (·.1.data == #[1,2])
#guard ((field 0x7875 #[1,2,1,2,1]).unixIds?).isNone
#guard ((field 10 (#[0,0,0,0,1,0,24,0] ++ (Blob.bytes (NtfsTimes.mk 1 2 3)).data)).ntfs?).any
  fun (_, xs) => (xs[0]?.bind ntfsTimes?).any (·.created == 3)
#guard (extensions64? ⟨#[1,0,1,0,0,0,42]⟩).any fun xs => xs[0]?.any (·.data.data == #[42])
#guard (extensions64? ⟨#[1,0,1,0,0,0]⟩).isNone
#guard (Directory.read? 0 ⟨#[80,75,6,8,1,0,0,0,42,80,75,5,5,1,0,43]⟩).any fun d =>
  d.archiveExtra.any (·.2.data == #[42]) && d.digitalSignature.any (·.2.data == #[43])
#guard (layoutIn ScalarABI.Target.i386SysV End64).toPair == (56, 1)
#guard (layoutIn ScalarABI.Target.win64 CentralHeader).toPair == (46, 1)
#guard (layoutOf Descriptor).toPair == (24, 1)

end Silmaril.Formats.Zip.Examples
