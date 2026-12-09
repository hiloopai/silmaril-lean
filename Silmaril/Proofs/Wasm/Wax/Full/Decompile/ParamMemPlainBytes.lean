module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
public import Silmaril.Wasm.Validation.Types
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

/-! # Proofs: production encoder success and same-bytes decoding of `memPlainMod mt`

* `encU_length_le`: `n < 2^(7(k+1))` gives `|encU n| ≤ k + 1`; so the encoding of a `u64` has at
  most ten bytes and `memBytes mt` at most twenty-one.
* `encMemory_eq`: under `mt.Valid`, production `encMemory mt` succeeds with `memBytes mt`. The
  only check is `encU32` on the `i32` limits, which `mt.Valid` bounds by `2^16`.
* `encodeModule_memPlain`: production `encodeModule?` writes exactly `header ++ memSec mt`. The
  memory section passes `encSection`'s `u32` length check; every other section is empty and is
  closed by kernel evaluation.
* `decode_memPlain`: the existing `encodeModule?_sound` and `decodeModule_complete` (the locals
  limit is vacuous: no functions) decode those same bytes back to `memPlainMod mt`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

theorem encU_length_le : ∀ (k n : Nat), n < 2 ^ (7 * (k + 1)) → (encU n).length ≤ k + 1
  | 0, n, h => by
    rw [encU]; split
    · simp
    · omega
  | k + 1, n, h => by
    rw [encU]; split
    · simp
    · have := encU_length_le k (n / 0x80) (by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        calc n < 2 ^ (7 * (k + 1 + 1)) := h
          _ = 2 ^ (7 * (k + 1)) * 0x80 := by rw [show 7 * (k + 1 + 1) = 7 * (k + 1) + 7 by ring, pow_add]; rfl)
      simp; omega

theorem encU_length_le_ten {n : Nat} (h : n < 2 ^ 64) : (encU n).length ≤ 10 :=
  encU_length_le 9 n (lt_of_lt_of_le h (by decide))

theorem encMemory_eq (mt : MemoryType) (hv : mt.Valid) : encMemory mt = .ok (memBytes mt) := by
  obtain ⟨ad, ⟨mi, ma⟩⟩ := mt
  cases ad <;> cases ma <;>
    simp_all [encMemory, memBytes, encU32, MemoryType.Valid, Limits.Valid, AddrType.width,
      AddrType.intType, IntType.width] <;>
    first | rfl | (split_ifs <;> first | rfl | omega)

theorem memBytes_length (mt : MemoryType) : (memBytes mt).length ≤ 21 := by
  obtain ⟨ad, ⟨mi, ma⟩⟩ := mt
  have h1 := encU_length_le_ten mi.isLt
  cases ad <;> cases ma <;> simp [memBytes] <;> (try rename_i hi; have := encU_length_le_ten hi.isLt) <;> omega

theorem encodeModule_memPlain (mt : MemoryType) (hv : mt.Valid) :
    encodeModule? (memPlainMod mt) = .ok (header ++ memSec mt) := by
  have hme : encVec encMemory [mt] = .ok ([0x01] ++ memBytes mt) := by
    have he1 : encU 1 = [1] := by rw [encU]; simp
    simp [encVec, encList, encMemory_eq mt hv, encU32, bind, Except.bind, pure, Except.pure, he1]
  have hl := memBytes_length mt
  have hs : encSection 5 1 ([0x01] ++ memBytes mt) = .ok (memSec mt) := by
    simp [encSection, encU32, memSec, show (memBytes mt).length + 1 < 4294967296 by omega]
    rfl
  unfold encodeModule? encodeModuleWith?
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [memPlainMod, hme, hb, List.length_singleton, hs]
  rw [show header ++ memSec mt = header ++ [] ++ [] ++ [] ++ [] ++ memSec mt ++ [] ++ [] ++ [] ++ [] ++
    [] ++ [] ++ [] ++ [] by simp]
  with_unfolding_all rfl
theorem decode_memPlain (mt : MemoryType) (hv : mt.Valid) :
    Binary.Core.Decode.decodeModule ⟨(header ++ memSec mt).toArray⟩ = .ok (memPlainMod mt) := by
  have he := encodeModule?_sound (encodeModule_memPlain mt hv)
  exact Binary.Core.Decode.decodeModule_complete (b := ⟨(header ++ memSec mt).toArray⟩)
    (by simpa using he) (by intro f hf; simp [memPlainMod] at hf)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainBytes
