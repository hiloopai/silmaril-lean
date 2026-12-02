module

public import Silmaril.Prelude.Bits.Thms
public import Silmaril.Prelude.Bytes.Elab.Defs

/-! # Kernel bits: kernel-only examples and cost checks

Every fact here is checked by the kernel (`decide +kernel` or `rfl`) or by `#reduce`; nothing
is evaluated natively. The `hello` facts carry an explicit `maxHeartbeats` budget, so a change
that makes a route materially more expensive fails the build with a deterministic timeout. The
budgets are about twice the least passing value measured by `benchmarks/kernel-bits/bench.py`
(see its README for the measured values, the list baseline and the limits).

`hello` is the pinned `hello-gcc` (15,960 bytes, 127,680 bits; SHA-256
`6964f3f23e27cfd2b6c26bd469cb210ff000dd359fc9988138cadc96683065c7`), the canonical
`KBytes` tree of 4096-byte leaves (`Silmaril.Prelude.Bytes.KernelExamples`). Its bits are
`ofKBytes hello`: the same leaves, relabelled.
-/

@[expose] public section

namespace Silmaril.KBits.KernelExamples

open Silmaril.KBits

/-! ## Edge cases -/

/-- Logical offset `0` is the high bit of the first octet. -/
example : (ofKBytes (.leaf 1 0x80)).toList = [true, false, false, false, false, false, false, false] := by
  decide +kernel

/-- Offset `7` is the low bit of the first octet; a one-bit window is canonical as `0x80`. -/
example : (ofKBytes (.leaf 1 0x01)).read 7 1 = 0x80 := by decide +kernel

/-- Bits of a leaf beyond its length are ignored, and padding comes back zero. -/
example : (leaf 3 0xFF).read 0 3 = 0xE0 := by decide +kernel
example : (ofList [true, true, true]).read 0 3 = 0xE0 := by decide +kernel

/-- Empty windows and empty strings. -/
example : empty.toList = [] := rfl
example : (ofKBytes (.leaf 2 0xABCD)).read 5 0 = 0 := by decide +kernel
example : (empty.window 0 0).bytes.len = 0 := rfl

/-- An unaligned/unaligned seam: a 3-bit leaf then a 5-bit leaf, read across the seam. -/
example : (ofList [true, false, true] ++ ofList [true, true, false, false, true]).read 1 6 =
    0x70 := by decide +kernel

/-- The same window as padded bytes: one byte, its two low (padding) bits zero, length 6. -/
example : ((ofList [true, false, true] ++ ofList [true, true, false, false, true]).window 1 6).bytes.toList =
    [0x70] := by decide +kernel

-- `#reduce` agrees on a tiny window.
/-- info: 112 -/
#guard_msgs in
#reduce (ofList [true, false, true] ++ ofList [true, true, false, false, true]).read 1 6

/-- Checked aligned bytes: none for 6 bits, and the 8-bit rope comes back as one byte. -/
example : ((ofList [true, false, true] ++ ofList [true, true, false]).toKBytes?).isNone := by
  decide +kernel
example : ((ofList [true, false, true] ++ ofList [true, true, false, false, true]).toKBytes?).map
    KBytes.toList = some [0xB9] := by decide +kernel

/-! ## `hello`: windows against fixed values

The expected values are the packed windows computed from the file by an independent Python
model (`benchmarks/kernel-bits/bench.py` lists the cases). -/

kbytes_def hello from_file "../../../examples/dyn/pinned/hello-gcc"

/-- All 127,680 bits, sharing `hello`'s leaves. -/
noncomputable def helloBits : KBits := ofKBytes hello

theorem helloBits_wf : helloBits.wf = true := by
  rw [helloBits, wf_ofKBytes]; exact hello.wf_true

/-- Aligned reuse: the bytes come back as the very same tree, structurally. -/
theorem helloBits_toKBytes : helloBits.toKBytes? = some hello := toKBytes?_ofKBytes hello

set_option maxHeartbeats 20 in
/-- Unaligned/unaligned across the leaf seam at bit 32768 (octets 4094 to 4099). -/
theorem seam : helloBits.read (32768 - 13) 40 = 1062880151296 := by decide +kernel

/-- The same window as bits, by the theorems rather than by evaluation. -/
theorem seam_toList :
    Packed.toList 40 1062880151296 = (helloBits.toList.drop (32768 - 13)).take 40 := by
  rw [← seam, toList_read _ _ _ helloBits_wf (by rw [helloBits, len_ofKBytes, hello.len_eq]; decide)]

set_option maxHeartbeats 50 in
/-- Aligned reuse: the byte-aligned bit window of the second program header is the `KBytes`
read of its 56 bytes, the same packed number. -/
theorem phdr1_aligned : helloBits.read (8 * 120) (8 * 56) =
    (hello.read 120 56) := by decide +kernel

/-! ## `hello`: canonical equality of differently shaped trees -/

/-- The same bits as `helloBits`, as a rope cut at an unaligned bit offset. -/
noncomputable def ropeBits : KBits :=
  helloBits.slice 0 40001 ++ helloBits.slice 40001 (127680 - 40001)

set_option maxHeartbeats 40 in
/-- The whole file but three bits, packed from both shapes and compared as one `Nat`. Every
node straddle in the rope is unaligned, so this runs the mask route on 16 KB numbers. -/
theorem rope_read : helloBits.read 3 (127680 - 3) = ropeBits.read 3 (127680 - 3) := by
  decide +kernel

set_option maxHeartbeats 4000 in
/-- The list baseline on a 448-bit window: the same fact by materialising `List Bool`. -/
theorem rope_list_small :
    (helloBits.toList.drop (8 * 64 + 3)).take (8 * 56) =
      (ropeBits.toList.drop (8 * 64 + 3)).take (8 * 56) := by
  decide +kernel

end Silmaril.KBits.KernelExamples
