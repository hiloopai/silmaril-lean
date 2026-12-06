module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # Proofs: the resolve-and-project stage on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveToCore_constLowered (s : String) (v : Nat) (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (constLowered s) = .ok (constI32 v.toUInt32.toBitVec) := by
  have hc : Resolve.const (.i32 s) = .ok (.i32 v.toUInt32) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls, Resolve.plain env ls (.const (.i32 s)) = .ok (.const (.i32 v.toUInt32)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls, Resolve.instrs env ls [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have he : SugarExpand.expandChecked (constLowered s) = .ok (constLowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (constLowered s) = constLowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [constLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil, hi]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
