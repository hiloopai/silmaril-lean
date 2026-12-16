GZIP = {
    "FixedHeader": "id1:8 id2:8 method:8 flags:8 mtime:32 xfl:8 os:8",
    "ExtraHeader": "si1:8 si2:8 length:16",
    "Trailer": "crc32:32 isize:32",
}
ZIP = {
    "LocalHeader": ("signature:32 versionNeeded:16 flags:16 method:16 modTime:16 modDate:16 "
                    "crc32:32 compressedSize:32 uncompressedSize:32 nameLength:16 extraLength:16"),
    "CentralHeader": ("signature:32 versionMadeBy:16 versionNeeded:16 flags:16 method:16 "
                      "modTime:16 modDate:16 crc32:32 compressedSize:32 uncompressedSize:32 "
                      "nameLength:16 extraLength:16 commentLength:16 diskStart:16 "
                      "internalAttrs:16 externalAttrs:32 localOffset:32"),
    "EndRecord": ("signature:32 disk:16 directoryDisk:16 entriesHere:16 entries:16 "
                  "directorySize:32 directoryOffset:32 commentLength:16"),
    "End64": ("signature:32 recordSize:64 versionMadeBy:16 versionNeeded:16 disk:32 "
              "directoryDisk:32 entriesHere:64 entries:64 directorySize:64 directoryOffset:64"),
    "Locator64": "signature:32 disk:32 endOffset:64 disks:32",
    "ExtraHeader": "id:16 length:16",
    "SectorHeader64": "id:16 length:32",
    "DigitalSignature": "signature:32 length:16",
    "ArchiveExtraHeader": "signature:32 length:32",
    "Sizes64": "uncompressedSize:64 compressedSize:64",
    "Descriptor32": "crc32:32 compressedSize:32 uncompressedSize:32",
    "Descriptor64": "crc32:32 compressedSize:64 uncompressedSize:64",
    "SignedDescriptor32": "signature:32 crc32:32 compressedSize:32 uncompressedSize:32",
    "SignedDescriptor64": "signature:32 crc32:32 compressedSize:64 uncompressedSize:64",
    "UnicodeHeader": "version:8 crc32:32",
    "NtfsTimes": "modified:64 accessed:64 created:64",
}
ARMS = {
    "bare32": "Descriptor32", "bare64": "Descriptor64",
    "signed32": "SignedDescriptor32", "signed64": "SignedDescriptor64",
}


def common(t, count):
    print(f"""
private abbrev {t}.defaultCheck : CTypeLike {t} CScalar := inferInstance
private abbrev {t}.profileCheck (abi : Target) : CTypeLikeIn abi {t} CScalar := inferInstance
private theorem {t}.freeCheck : PointerFree {t} := inferInstance
private theorem {t}.fullCheck : PointerMeta.Full {t} CScalar := ⟨by decide +kernel⟩
private theorem {t}.full32Check : PointerMeta.FullIn Target.i386SysV {t} CScalar := ⟨by decide +kernel⟩
private theorem {t}.variantCountCheck : (shapeOf {t}).variants.count = {count} := rfl""")
    for i in range(count):
        for kind in ("direct", "indirect", "either", "unknown"):
            print(f"private theorem {t}.{kind}{i} : "
                  f"(PointerMeta.fields {t} ({i} : Fin {count})).{kind} = [] := by decide +kernel")


def record(t, spec):
    common(t, 1)
    fields = spec.split()
    print(f"""
private theorem {t}.singletonCheck : (shapeOf {t}).variants.type (0 : Fin 1) = {t} := rfl
private theorem {t}.countCheck : (StructLike.fields {t}).count = {len(fields)} := rfl
private theorem {t}.indexCheck (i : Fin {len(fields)}) :
    (StructLike.fields {t}).toFin ((StructLike.fields {t}).fromFin i) = i := rfl""")
    for i, field in enumerate(fields):
        label, width = field.split(":")
        index = f"{t}.field.{label}"
        print(f"""
private theorem {t}.check_{label} (x : {t}) :
    {index}.val = {i} ∧ (StructLike.fields {t}).name {index} = "{label}" ∧
    (StructLike.fields {t}).type {index} = UInt{width} ∧
    ({t}.reflectedFields {index}).get x = x.{label} := ⟨rfl, rfl, rfl, rfl⟩""")


def descriptor():
    common("Descriptor", len(ARMS))
    for i, (ctor, t) in enumerate(ARMS.items()):
        print(f"""
private theorem Descriptor.check_{ctor} :
    (shapeOf Descriptor).variants.name ({i} : Fin 4) = "{ctor}" ∧
    (shapeOf Descriptor).variants.type ({i} : Fin 4) = {t} ∧
    ((shapeOf Descriptor).fields ({i} : Fin 4)).type (0 : Fin 1) = {t} := ⟨rfl, rfl, rfl⟩
private theorem Descriptor.get_{ctor} (d : Descriptor) (x : {t}) :
    Descriptor.reflectedArms.get? {i} d = some x ↔ Descriptor.{ctor} x = d :=
  Descriptor.reflectedArms.get?_eq_some_iff {i} d x""")
    print("""
private theorem descriptor_untagged : (bindingOf Descriptor).tag? = none := rfl
private theorem wrong_arm (x : SignedDescriptor64) :
    Descriptor.reflectedArms.get? 1 (.signed64 x) = none := rfl
private theorem active_storage :
    ((bindingOf Descriptor).field (1 : Fin 4) (0 : Fin 1)).node.layout.size = 20 ∧
      (layoutOf Descriptor).size = 24 := by decide +kernel
private theorem offset_positions :
    ((bindingOf CentralHeader).field (0 : Fin 1) CentralHeader.field.localOffset).offset = 42 ∧
    ((bindingIn Target.i386SysV End64).field (0 : Fin 1) End64.field.directoryOffset).offset = 48 :=
  by decide +kernel
private abbrev pointerControl : Pointer (TypedPtr UInt8) := inferInstance
private theorem negativeChecks : True := by
  fail_if_success have _ : Pointer UInt64 := inferInstance
  fail_if_success have _ : PointerFree (Archive 0) := inferInstance
  trivial""")


if __name__ == "__main__":
    print("""module
import Silmaril.Formats.Compression.Gzip.Wire.Thms
import Silmaril.Formats.Zip.Thms
import Silmaril.Prelude.PointerMeta.Full
import Silmaril.Prelude.CReflect.Projection
import Silmaril.Prelude.CUnion.Thms
open Silmaril CReflect ScalarABI
namespace Silmaril.Formats.Compression.Gzip.Wire""")
    for name, fields in GZIP.items():
        record(name, fields)
    print("""
private theorem mtime_position :
    ((bindingOf FixedHeader).field (0 : Fin 1) FixedHeader.field.mtime).offset = 4 :=
  by decide +kernel
end Silmaril.Formats.Compression.Gzip.Wire
namespace Silmaril.Formats.Zip""")
    for name, fields in ZIP.items():
        record(name, fields)
    descriptor()
    print("end Silmaril.Formats.Zip")
