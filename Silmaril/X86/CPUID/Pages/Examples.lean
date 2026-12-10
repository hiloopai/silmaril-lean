module

public import Silmaril.X86.CPUID.Pages

/-! # Synthetic CPUID observations. No instruction execution or host assumptions. -/

namespace Silmaril.X86.CPUID.Pages

example (x : Payload12) : Payload12.unpack x.pack = x := by simp
example (x : VendorTriple) : (Payload12.unpack x).pack = x := by simp
example : Payload12.genuineIntel.pack.ebx = 0x756e6547 := rfl
example : Payload12.authenticAMD.pack.edx = 0x69746e65 := rfl
example : Payload12.centaurHauls.pack.ecx = 0x736c7561 := rfl
example : (cpuid_string! "é0123456789").pack.ebx = 0x3130a9c3 := by decide
example : (Payload12.unpack ⟨0xff00ff00, 0xffffffff, 0⟩).b7 = 255 := by decide

/-- error: expected exactly 12 UTF-8 bytes -/
#guard_msgs in
example : Payload12 := cpuid_string! "GenuineInte"

/-- error: expected exactly 12 UTF-8 bytes -/
#guard_msgs in
example : Payload12 := cpuid_string! "é12345678901"

example (x : Leaf0Page) : Leaf0Page.ofWords x.toWords = x := by simp
example (x : Leaf1Page) : Leaf1Page.ofLeaf1 x.toLeaf1 = x := by simp
example (x : Leaf1Eax) (v : Leaf1Eax.processorType.Value) :
    (Leaf1Eax.processorType.set x v).processorType = v := by simp

example : Leaf1Eax.signature ⟨0x000906ea⟩ = ⟨6, 158, 10⟩ := by decide
example : Leaf1Eax.signature ⟨0x000906ea⟩ .amd = ⟨6, 14, 10⟩ := by decide
example : Leaf1Eax.signature ⟨0x00a20f12⟩ .amd = ⟨25, 33, 2⟩ := by decide
example : Leaf1Ebx.clflushBytes ⟨0x800⟩ = 64 := by decide
example : Leaf1Edx.layout.reservedMask = 0x40100400 := by decide
example : Leaf1Ecx.layout.reservedMask = 0x10000 := by decide
example : Leaf1Eax.reserved (Leaf1Eax.processorType.set ⟨-1⟩ .dual) = 0xf000c000 := by decide

example (q : CPUIDQuery) (w : CPUIDWords) : (decode q w).query = q := rfl
example (q : CPUIDQuery) (x : Data q) : WordCodec.decode (WordCodec.encode x) = x := by simp
example (q : CPUIDQuery) (w : CPUIDWords) :
    WordCodec.encode (WordCodec.decode w : Data q) = w := by simp
example (n : UInt32) (w : CPUIDWords) :
    (Data.leaf0 (decode ⟨0, n⟩ w)).toWords = w := Leaf0Page.to_of w

private def sample (leaf sub : UInt32) (a b c d : UInt32) : Data ⟨leaf, sub⟩ :=
  decode ⟨leaf, sub⟩ ⟨a, b, c, d⟩

example : (sample 7 0 65536 32 0 0).field? .intel "maxSubleaf" = some 65536 := by decide
example : (sample 7 0 0 32 0 0).flag? .intel "avx2" = some true := by decide
example : (sample 7 0 0 0 0 0).flag? .amd "avx2" = some false := by decide
example : (sample 7 1 0 32 0 0).flag? .intel "avx2" = none := by decide
example : (sample 7 1 16 0 0 0).flag? .amd "avxVnni" = some true := by decide
example : (sample 7 2 0 32 0 1).flag? .intel "psfd" = some true := by decide
example : (sample 7 9 0 32 0 0).flag? .intel "avx2" = none := by decide

/--
error: Application type mismatch: The argument
  x
has type
  PageId.structuredFeatures.At 1
but is expected to have type
  PageId.structuredFeatures.At
in the application
  Data.avx2 x
-/
#guard_msgs in
example (x : PageId.At .structuredFeatures 1) : Bool := Data.avx2 x

-- The same bits have different meanings in the three XSAVE layouts.
example : Data.xcr0 (sample 0xd 0 7 0 0 1) = 0x100000007 := by decide
example : Data.xss (sample 0xd 1 7 0 0x800 0) = 0x800 := by decide
example : (sample 0xd 1 7 0 0 0).flag? .intel "xsaveopt" = some true := by decide
example : (sample 0xd 2 256 576 2 0).field? .intel "componentOffset" = some 576 := by decide
example : (sample 0xd 2 256 576 2 0).field? .intel "maximumBytes" = none := by decide
example : (sample 0xd 62 11 2 3 4).field? .amd "componentSize" = some 11 := by decide
example : (sample 0xd 63 1 2 3 4).field? .intel "componentSize" = none := by decide
example : (sample 0xd 64 1 2 3 4).field? .intel "componentSize" = none := by decide

-- A hole in 18H does not have the same meaning as a cache terminator.
example : (sample 4 5 0 0 0 0).nullRecord? .intel = some .terminator := by decide
example : (sample 0x18 3 0 0 0 0).nullRecord? .intel = some .hole := by decide
example : (sample 0x18 0 5 0 0 0).nullRecord? .intel = none := by decide
example : (sample 4 3 0x21 0x1c0003f 63 0).cacheBytes? .intel = some 32768 := by decide
example : (sample 4 0 1 0 0xffffffff 0).cacheBytes? .intel = some (2 ^ 32) := by decide
example : (sample 0x8000001d 0 0x201 0 0 0).cacheBytes? .amd = none := by decide
example : (sample 0x8000001d 1 0xffffffff 0 0 4).field? .amd "coreIdsMinusOne" = none := by decide
example : (sample 0x8000001d 1 1 0 0 4).role? .amd .edx 2 = some .reserved := by decide
example : (sample 0x80000005 0 0 0 0xab00 0).field? .amd "l1DataLinesPerTag" = some 0xab :=
  by decide
example : (sample 0x80000006 0 0 0 0xab00 0).field? .amd "l1DataLinesPerTag" = none := by decide
example : (sample 0x80000006 0 0 0 0xab00 0).field? .amd "l2Associativity" = some 10 := by decide
example : (sample 0x80000008 0 0 0 0x400f 0).field? .amd "threadsMinusOne" = some 15 := by decide
example : (sample 0x80000008 0 0 0 0x400f 0).field? .intel "threadsMinusOne" = none := by decide
example : (sample 0x1f 1 0 0xff000004 0x201 0).field? .intel "logicalProcessors" = some 4 :=
  by decide
example : (sample 0xb 1 0 4 0x201 0).query ≠ (sample 0x1f 1 0 4 0x201 0).query := by decide

example : Data.descriptorBytes (sample 2 0 0x0601 0x80000042 0x7d 0) = [6, 0x7d] := by decide
example : (sample 2 0 1 0x80000042 0 0).field? .intel "descriptor4" = none := by decide
example : Data.tscHz? (sample 0x15 0 3 250 24000000 0xffffffff) = some (6000000000, 3) :=
  by decide
example : Data.tscHz? (sample 0x15 0 0 250 24000000 0) = none := by decide
example : (sample 0x15 7 1 2 3 4).field? .intel "crystalHz" = some 3 := by decide
example : (sample 0x15 7 1 2 3 4).flag? .intel "crystalHz" = none := by decide
example : (sample 0x80000002 0 0x4241 0xff 0 0).bytes.take 5 = [65, 66, 0, 0, 255] := by decide

-- Tagged records and sparse resource identifiers.
example : (sample 0x12 3 0xabc001 0 0 0).field? .intel "epcSectionAddrLow" = some 0xabc :=
  by decide
example : (sample 0x12 3 0xabc002 0 0 0).field? .intel "epcSectionAddrLow" = none := by decide
example : (sample 0x1b 1 2 3 4 5).role? .intel .ebx 0 = some .unlisted := by decide
example : (sample 0x1b 1 2 3 4 5).nullRecord? .intel = none := by decide
example : (sample 0x10 4 0 0 0 0).role? .intel .eax 0 = none := by decide
example : (sample 0x10 0 0 2 0 0).flag? .intel "catL3" = some true := by decide
example : (sample 0x10 0 0 2 0 0).flag? .amd "catL3" = none := by decide
example : (sample 0x10 0 0 2 0 0).flag? .amd "l3AllocTable" = some false := by decide
example : (sample 0x10 0 0 2 0 0).flag? .amd "l3AllocProse" = some true := by decide
example : (sample 0x28 6 2 0 0 0).flag? .intel "packageEnable" = some true := by decide
example : (sample 0x1e 1 16 0 0 0).flag? .intel "amxFp8" = some true := by decide
example : (sample 0x24 0 0 0x70002 0 0).role? .intel .ebx 16 = some .reserved := by decide
example : (sample 0x80000020 5 0 19 0 0).field? .amd "maxCounterId" = some 19 := by decide
example : (sample 0x80000020 4 0 19 0 0).field? .amd "maxCounterId" = none := by decide
example : (sample 0x80000025 0 0 0 0 4).flag? .amd "rmpDirty" = some true := by decide
example : (sample 0x80000026 1 0 0xa0000004 0x201 0).field? .amd "coreType" = none := by decide
example : (sample 0x80000026 0 0 0xa0000004 0x100 0).field? .amd "coreType" = some 10 := by decide

example : PageId.ofQuery ⟨0x80000024, 0⟩ = none := by decide
example : (sample 0xffffffff 0xfffffffe 1 2 3 4).role? .amd .eax 0 = none := by decide
example : encode (sample 0xffffffff 0xfffffffe 1 2 3 4) = ⟨1, 2, 3, 4⟩ := rfl

end Silmaril.X86.CPUID.Pages
