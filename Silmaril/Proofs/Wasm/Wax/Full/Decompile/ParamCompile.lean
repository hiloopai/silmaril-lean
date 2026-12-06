module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # Proofs: the resolve-and-project stage on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

private def candFt : Target.TFuncType := Target.FuncType.mk #[] #[Target.ValType.i32]

/-- **Candidate** lowered text module of `constAst` with literal text `s`. It is provisional and
private until the lowering lane publishes the shared definition. It agrees with the production
lowering's rendered WAT on representative literals (checked executably). -/
private def candidateConstLowered (s : String) : Target.Text.Module :=
  { name := none
    fields := [.types #[(some "t_0", { typ := .func candFt, supertype := none, final := true })],
      .func (some "f_0") (some (.id "t_0"), some candFt) [] [.const (.i32 s)] ["run"] none] }

private theorem resolveToCore_candidate (s : String) (v : Nat) (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (candidateConstLowered s) = .ok (constI32 v.toUInt32.toBitVec) := by
  have hc : Resolve.const (.i32 s) = .ok (.i32 v.toUInt32) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls, Resolve.plain env ls (.const (.i32 s)) = .ok (.const (.i32 v.toUInt32)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls, Resolve.instrs env ls [.const (.i32 s)] = pure [.const (.i32 v.toUInt32)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have he : SugarExpand.expandChecked (candidateConstLowered s) = .ok (candidateConstLowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (candidateConstLowered s) = candidateConstLowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [candidateConstLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil, hi]
  with_unfolding_all rfl

theorem exists_lowered_resolveToCore :
    ∃ L : String → Target.Text.Module, ∀ s v, Resolve.intBits 32 s = .ok v →
      resolveToCore (L s) = .ok (constI32 v.toUInt32.toBitVec) :=
  ⟨candidateConstLowered, resolveToCore_candidate⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
