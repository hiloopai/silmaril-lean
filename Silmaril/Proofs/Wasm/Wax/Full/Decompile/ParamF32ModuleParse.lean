module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Parse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatInner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse

@[expose] public section

/-! # Proofs: the `f32` ascribed literal, and the `f32` module read-back

`exprF32Lit` discharges `Task.exprF32Lit b` for every `b`:

* `FloatInner.expr_float_signed_colon` parses the inner signed float, at fuel `n + 6`. Its
  tail-stop at the `:` is #8735's `frun_exprTail_colon`.
* `drop_inner` locates the inner window and the `: f32 )` tail.
* #8735's `CTreeParse.expr_ascribed` parses the parenthesized ascription before `;`, at outer
  fuel `n + 8`.
* `reloc_f32` relocates the ascription node to `Convert.floatLit .f32 b`.

The header `F32ModuleParse.Thms` then instantiates `F32Parse`'s conditional module theorems.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem exprF32Lit (b : BitVec 32) : Task.exprF32Lit b := by
  intro ts n i r h
  obtain ⟨hin, hcol⟩ := drop_inner h
  obtain ⟨e, he, hrel⟩ := expr_float_signed_colon (n := n + 2) hin
    (fun _ _ _ _ _ => CTreeParse.frun_exprTail_colon hcol)
  obtain ⟨l, hasc⟩ := CTreeParse.expr_ascribed (t := .f32) (mp := 0) (u := .semi)
    (h₀ := by rw [h, f32LitKinds_eq]; rfl) he hcol (Or.inl (by simp))
  refine ⟨_, ?_, reloc_f32 b l hrel⟩
  rw [hasc, f32LitKinds_eq]
  simp only [List.length_cons, List.length_append, List.length_nil]
  congr 2
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleParse
