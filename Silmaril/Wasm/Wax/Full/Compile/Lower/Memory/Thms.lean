module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Defs

@[expose] public section

/-! # Laws of the memory lane's immediate maps

* **Method names are lossless.** Each table (`Scalar`, `Family`, `SimdKind`) reads its
  own spellings back, and the three tables and the management methods share no
  spelling. So the order in which the dispatcher tries them (upstream's
  `call_instruction` order) does not change which form a method name denotes.
* **Lowering is lossless on immediates.** A scalar access, an atomic operation and a
  SIMD access determine the method, the memory index, the memarg, the lane and the
  `i32`/`i64` choice they were lowered from (`scalarOf?`, `familyOf`, `simdOf?`).
* **Soundness on the threads profile.** Every atomic operation the lowering produces
  exists: it has a sub-opcode in the threads table (`Target.Atomics.opcode?`).
  (`AtomicOp` can also represent operations that do not exist, such as
  `i32.atomic.load32_u`.)
* **Default alignments are valid.** The natural alignment of every access, the
  default `align`, is a power of two at most 16, so it passes `check_memarg` and the
  encoder.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Memory

open Target
open Elab.Memory (Scalar Family AWidth SimdKind isMgmt)

theorem Scalar.ofName?_name (s : Scalar) : Scalar.ofName? s.name = some s := by
  cases s <;> rfl

theorem Family.ofMethodName?_methodName (f : Family) :
    Family.ofMethodName? f.methodName = some f := by
  rcases f with w | w | ⟨op, w⟩ | t | _ <;> (try cases w) <;> (try cases op) <;> (try cases t) <;> rfl

theorem SimdKind.ofName?_name (k : SimdKind) : SimdKind.ofName? k.name = some k := by
  rcases k with op | _ | w | w | w <;> (try cases op) <;> (try cases w) <;> rfl

/-- The method spellings of the scalar, atomic, SIMD and management forms are pairwise
distinct. -/
theorem spellings_disjoint :
    (∀ s ∈ Scalar.all, ∀ f ∈ Family.all, s.name ≠ f.methodName) ∧
    (∀ s ∈ Scalar.all, ∀ k ∈ SimdKind.all, s.name ≠ k.name) ∧
    (∀ f ∈ Family.all, ∀ k ∈ SimdKind.all, f.methodName ≠ k.name) ∧
    (∀ s ∈ Scalar.all, isMgmt s.name = false) ∧
    (∀ f ∈ Family.all, isMgmt f.methodName = false) ∧
    (∀ k ∈ SimdKind.all, isMgmt k.name = false) := by
  decide

theorem scalarOf?_scalarInstr (m : TIdx) (ma : MemArg) (wide : Bool) (s : Scalar) :
    scalarOf? (scalarInstr m ma wide s) = some (m, ma, s, wide && s.isNarrowStore) := by
  cases s <;> cases wide <;> rfl

theorem familyOf_atomicOp (wide : Bool) (f : Family) : familyOf (atomicOp wide f) = f := by
  rcases f with w | w | ⟨op, w⟩ | t | _ <;> (try cases w) <;> (try cases t) <;> cases wide <;> rfl

theorem opcode?_atomicOp (wide : Bool) (f : Family) :
    (Target.Atomics.opcode? (atomicOp wide f)).isSome := by
  rcases f with w | w | ⟨op, w⟩ | t | _ <;> (try cases w) <;> (try cases op) <;> (try cases t) <;>
    cases wide <;> decide

theorem simdOf?_simdInstr (m : TIdx) (ma : MemArg) (lane : Nat) (k : SimdKind) :
    simdOf? (simdInstr m ma lane k) = some (m, ma, k, if k.hasLane then lane else 0) := by
  cases k <;> rfl

theorem memArg_labels (natural offset align : Nat) :
    memArg natural [("offset", offset), ("align", align)] = ⟨offset, align⟩ := rfl

theorem memArg_default (natural : Nat) : memArg natural [] = ⟨0, natural⟩ := rfl

theorem natural_valid :
    (∀ s ∈ Scalar.all, s.natural ∈ [1, 2, 4, 8, 16]) ∧
    (∀ f ∈ Family.all, f.bytes ∈ [1, 2, 4, 8, 16]) ∧
    (∀ k ∈ SimdKind.all, k.natural ∈ [1, 2, 4, 8, 16]) := by
  decide

end Silmaril.Wasm.Wax.Full.Lower.Memory
