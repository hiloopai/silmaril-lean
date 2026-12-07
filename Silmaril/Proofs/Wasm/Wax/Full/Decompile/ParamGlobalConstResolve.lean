module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

/-! # Proofs: production `resolveToCore` on the lowered constant-global template

The proof follows `resolveToCore_constLowered` (`ParamCompile`). The only literal in the target is
the global's initializer, which `Resolve.module_` resolves through `Resolve.constExpr`, that is,
`Resolve.instrs` followed by `eraseHints`. So:
1. `hc`, `hp`, `hi`: the literal reader `Resolve.intBits 32 s = .ok v` gives the constant, the
   plain instruction and the one-instruction list;
2. `hce`: `constExpr` of the initializer is `[i32.const v]`;
3. `he`, `hprep`: sugar expansion and preparation leave the target unchanged;
4. the concrete field loops are rewritten with `hce`, and the literal-free remainder of `Resolve`
   and `Bridge.toCoreModule` is closed by kernel evaluation.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveToCore_gConstLowered (s : String) (v : Nat) (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (gConstLowered s) = .ok (gConstI32 v.toUInt32.toBitVec) := by
  have hc : Resolve.const (.i32 s) = .ok (.i32 v.toUInt32) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls,
      Resolve.plain env ls (.const (.i32 s)) = .ok (.const (.i32 v.toUInt32)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls,
      Resolve.instrs env ls [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have hce : ∀ env, Resolve.constExpr env [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env; simp only [Resolve.constExpr, hi]; rfl
  have he : SugarExpand.expandChecked (gConstLowered s) = .ok (gConstLowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (gConstLowered s) = gConstLowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [gConstLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    List.mapM_cons, List.mapM_nil, hce]
  with_unfolding_all rfl

theorem resolveToCore_gConstLowered_intSpelling (b : BitVec 32) :
    resolveToCore (gConstLowered (Decompile.Literal.intSpelling b)) = .ok (gConstI32 b) := by
  rw [resolveToCore_gConstLowered _ _ (Decompile.Literal.intBits_intSpelling (by decide) b),
    toUInt32_toNat_toBitVec]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve
