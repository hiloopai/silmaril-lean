module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumSig

@[expose] public section

/-! # The production type section on numeric signatures

For **every** list `sigs` of single-result numeric signatures, duplicates included, and in any
context:

* `typesCheck_sigs`: production `typesCheck?` (the module checker's `types?`) on
  `sigs.map sigRec` returns exactly `sigs.map sigDef`. `types_sigs` is the same statement for
  `defaultCheckers.types?` from the empty context, as `checkModule?` and the decompiler use it.
* `type_sigs`: in a context whose types are those definitions, type index `i < 2 ^ 32` looks up
  `sigs[i]?.map sigDef`. The guard `i < 2 ^ 32` is what makes the index exact.
* `funcOfDef_sig`: production `funcOfDef?` on `sigDef s` returns the parameters `nums s.1` and the
  single result `nums [s.2]`.
* `funcBody_local`: in a function body context, local `k` is parameter `k`.

The definitions are derived from the checker's own output, not assumed. The examples at the end
are concrete instances, checked by the kernel, on a heterogeneous list with a duplicate
signature: `(i32, i64, f64) → i64`, `(f32) → f32`, then `(i32, i64, f64) → i64` again.

**Scope:** final, supertype-free, single-result numeric function types only. There are no
reference types, multi-value results, or type references.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation

/-- **The production type-section checker on numeric signatures.** -/
theorem typesCheck_sigs (sigs : List NumSig) (C : Context) :
    typesCheck? RecTypeOkAt.check C (sigs.map sigRec) = some (sigs.map sigDef) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP.typesCheck_sigs sigs C

/-- The same, for the module checker's `types?` from the empty context. -/
theorem types_sigs (sigs : List NumSig) :
    defaultCheckers.types? {} (sigs.map sigRec) = some (sigs.map sigDef) :=
  typesCheck_sigs sigs {}

/-- Type index lookup in the returned definitions. -/
theorem type_sigs (sigs : List NumSig) (i : Nat) (h : i < 2 ^ 32) :
    ({ types := sigs.map sigDef } : Context).type? ⟨⟨i, h⟩⟩ = sigs[i]?.map sigDef :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP.type_sigs sigs i h

/-- `funcOfDef?` on a signature's definition. -/
theorem funcOfDef_sig (s : NumSig) : funcOfDef? (sigDef s) = some (nums s.1, nums [s.2]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP.funcOfDef_sig s

/-- The sequence of a signature's parameter types. -/
theorem toList_nums (l : List Silmaril.Wasm.NumType) : (nums l).toList = l.map (Ty.num ·) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP.toList_nums l

/-- In a function body context, local `k` is parameter `k`. -/
theorem funcBody_local (C : Context) (ps rs : List CValType) (k : Nat) :
    (C.funcBody ps rs []).locals[k]? = ps[k]?.map (⟨.set, ·⟩) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP.funcBody_local C ps rs k

/-! ## A heterogeneous example with a duplicate signature -/

/-- `(i32, i64, f64) → i64`. -/
def exSigA : NumSig := ([.int .i32, .int .i64, .float .f64], .int .i64)
/-- `(f32) → f32`. -/
def exSigB : NumSig := ([.float .f32], .float .f32)
/-- `exSigA`, `exSigB`, then `exSigA` again. -/
def exSigs : List NumSig := [exSigA, exSigB, exSigA]

/-- **Kernel-checked:** the production checker returns the three definitions. -/
theorem types_exSigs : defaultCheckers.types? {} (exSigs.map sigRec) =
    some [sigDef exSigA, sigDef exSigB, sigDef exSigA] :=
  types_sigs exSigs

/-- **Kernel-checked:** type index 2, the duplicate, looks up the same definition as index 0. -/
theorem type_exSigs_dup :
    ({ types := exSigs.map sigDef } : Context).type? ⟨⟨2, by decide⟩⟩ =
      ({ types := exSigs.map sigDef } : Context).type? ⟨⟨0, by decide⟩⟩ := by
  rw [type_sigs, type_sigs]; rfl

/-- **Kernel-checked:** index 2 unfolds to the heterogeneous parameters and the `i64` result. -/
theorem funcOfDef_exSigs_2 :
    (({ types := exSigs.map sigDef } : Context).type? ⟨⟨2, by decide⟩⟩).bind funcOfDef? =
      some (nums [.int .i32, .int .i64, .float .f64], nums [.int .i64]) := by
  rw [type_sigs]; exact funcOfDef_sig exSigA

end Silmaril.Wasm.Wax.Full.Decompile.Param
