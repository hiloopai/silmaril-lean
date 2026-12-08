module

public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms

/-! # Export sections from the generic criteria

* The one-export section `["run" ↦ func 0]` of `gConstI32` (`Wax.Full.Decompile.Param`; the
  module itself is not imported, since `Binaryen` does not depend on `Wax`) is
  `[7, 7, 1, 3, 'r', 'u', 'n', 0, 0]`, the `s7` that `Param.GlobalConst`'s proof uses.
* The two-export section `[n ↦ global 0, "run" ↦ func 0]` for a symbolic name `n` (the export
  section of #9889's `gConstI32Exp b (some n)`): it succeeds iff `n`'s UTF-8 size `L` satisfies
  `L + |encU L| + 9 < 2^32`, and its vector is then `L + |encU L| + 9` bytes long. -/

namespace Silmaril.Wasm.Binaryen.Exe.EncodeExportsTests

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

def runExport : Export := ⟨"run", .func ⟨⟨0, by decide⟩⟩⟩

def gExport (n : String) : Export := ⟨n, .global ⟨⟨0, by decide⟩⟩⟩

theorem runSection :
    (encVec encExport [runExport] >>= encSection 7 1) = .ok [7, 7, 1, 3, 0x72, 0x75, 0x6E, 0, 0] :=
  (exportSection_eq_ok [runExport] _).mpr
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem twoVec_length (n : String) :
    (exportVecBytes [gExport n, runExport]).length =
      n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 := by
  rw [exportVecBytes_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, exportBytes_length]
  have h2 : (encU 2).length = 1 := by decide +kernel
  have h0 : (encU 0).length = 1 := by decide +kernel
  have hr : "run".utf8ByteSize = 3 := by decide +kernel
  simp only [List.length_cons, List.length_nil, gExport, runExport, externIdxNat, Idx.toNat, hr,
    h2, h0]
  have h3 : (encU 3).length = 1 := by decide +kernel
  rw [h3]
  omega

/-- The two-export section: exactly when `L + |encU L| + 9 < 2^32`. -/
theorem twoSection_eq_ok (n : String) (out : List UInt8) :
    (encVec encExport [gExport n, runExport] >>= encSection 7 2) = .ok out ↔
      n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 < 2 ^ 32 ∧
        out = exportSectionBytes [gExport n, runExport] := by
  have he := exportSection_eq_ok [gExport n, runExport] out
  rw [twoVec_length] at he
  refine he.trans ?_
  constructor
  · rintro ⟨-, h, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨?_, h, rfl⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [gExport]
      omega
    · decide

example : (encVec encExport [gExport "g", runExport] >>= encSection 7 2) =
    .ok [7, 11, 2, 1, 0x67, 3, 0, 3, 0x72, 0x75, 0x6E, 0, 0] :=
  (twoSection_eq_ok "g" _).mpr ⟨by decide +kernel, by decide +kernel⟩

end Silmaril.Wasm.Binaryen.Exe.EncodeExportsTests
