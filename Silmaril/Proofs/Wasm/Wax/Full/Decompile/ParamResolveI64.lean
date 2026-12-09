module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

/-! # Proofs: resolve-and-project of the lowered `i64` constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ResolveI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveToCore_constI64Lowered (s : String) (v : Nat) (h : Resolve.intBits 64 s = .ok v) :
    resolveToCore (constI64Lowered s) = .ok (constI64 v.toUInt64.toBitVec) := by
  have hc : Resolve.const (.i64 s) = .ok (.i64 v.toUInt64) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls, Resolve.plain env ls (.const (.i64 s)) = .ok (.const (.i64 v.toUInt64)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls, Resolve.instrs env ls [.const (.i64 s)] = pure [.const (.i64 v.toUInt64)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have he : SugarExpand.expandChecked (constI64Lowered s) = .ok (constI64Lowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (constI64Lowered s) = constI64Lowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [constI64Lowered, constI64FuncField, List.filterMap, List.zipIdx, List.forIn_cons,
    List.forIn_nil, hi]
  with_unfolding_all rfl

theorem toUInt64_toNat_toBitVec (b : BitVec 64) : b.toNat.toUInt64.toBitVec = b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt64, UInt64.ofNat]

theorem resolveToCore_constI64Lowered_intSpelling (b : BitVec 64) :
    resolveToCore (constI64Lowered (Literal.intSpelling b)) = .ok (constI64 b) := by
  rw [resolveToCore_constI64Lowered _ _ (Literal.intBits_intSpelling (by decide) b),
    toUInt64_toNat_toBitVec]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ResolveI64
