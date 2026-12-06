module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFeatures.Thms

@[expose] public section

/-! # Proofs: the driver up to the two field passes on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lowerModuleAll_constAst_fields (b : BitVec 32) :
    ∃ K : Lower.FieldState → Except String (Target.Text.Module × List Pipeline.Provenance.Piece ×
        Bool × List Lower.FieldForm × List Lower.AliasForm),
      Lower.lowerModuleAll (constAst b) {} = (do
        let pre ← Lower.lowerFields { constFieldCtx b with globalsOnly := true } (constAst b)
          { env := constEnv }
        let st ← Lower.lowerFields
          { constFieldCtx b with allDefined := pre.defined, allGlobals := pre.env.globals }
          (constAst b) { env := constEnv }
        K st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_constAst b c e
  rw [declaresCustomDescriptors_constAst] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_constAst, hb, checkModule_constAst, flattenConditionals_constAst,
    collectEnv_constAst, declaresCustomDescriptors_constAst, checkCompactImports_constAst,
    compactImportsOn_constAst, customDescriptorsOn_constAst, hf, pure_bind]
  exact ⟨_, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
