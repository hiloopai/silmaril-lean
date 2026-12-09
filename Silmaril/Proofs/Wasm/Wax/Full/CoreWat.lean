module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Thms

@[expose] public section

/-! # The singleton is in #8425's subprofile -/

namespace Silmaril.Proofs.Wasm.Wax.Full.CoreWat

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

theorem singleI32Const_shape : singleI32Const =
    typeImportsMemoriesGlobalsFuncsExportsModule [([], [.num (.int .i32)])] [] [] []
      [i32ConstFunction ⟨⟨0, by decide⟩⟩ 7] [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] := by
  rfl

theorem singleI32Const_member : I32ConstFunctionsExports singleI32Const := by
  rw [singleI32Const_shape]
  refine ⟨_, _, _, _, _, _, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    refine ⟨by simp, ?_, by decide, by decide⟩
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact .i32
  · intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    exact ⟨_, _, _, rfl, rfl⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨by decide, trivial⟩

end Silmaril.Proofs.Wasm.Wax.Full.CoreWat
