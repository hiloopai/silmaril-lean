module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Wax.Full Decompile.Param PlainReadback
open Silmaril.Formats.SExpEncoding

theorem ctree_fields (t : IntType) (c : CTree t) :
    Fields (ctreeWaxTree t c) (ctreeFields t c) (cpassOuts t c) (cpassOuts t c) := by
  have h : Pass (passCtx t) (ctreeFields t c) (cpassOuts t c) :=
    .cons (field_type _ t) (.cons (cfield_passCtx t c) .nil)
  have hp : provisional (ctreeFields t c) = passCtx t := cprovisional_eq t c
  have hr : context (cpassOuts t c) = passCtx t := crefined_eq t c
  refine ⟨?_, hp.symm ▸ h, hr.symm ▸ h, rfl, hr.symm ▸ passCtx_ok t, rfl, ?_⟩
  · simp only [Source.moduleFields?, ctreeWaxTree, ctreeFields, toList?_listOf,
      Option.bind_eq_bind, Option.bind_some]
    simp
  · exact Nat.zero_le 1

theorem ctree_matches (t : IntType) (c : CTree t) :
    ∃ o, Resolve.module_ {} (ctreeLowered t c) = .ok o ∧
      Matches (ctreeLowered t c) o.payload := by
  have h := resolveToCore_ctreeLowered t c
  unfold resolveToCore at h
  cases ho : Resolve.module_ {} (ctreeLowered t c) with
  | error => rw [ho] at h; contradiction
  | ok o =>
    simp only [ho, bind, Except.bind] at h
    cases hm : Bridge.toCoreModule o.payload with
    | error => rw [hm] at h; contradiction
    | ok v =>
      obtain ⟨m, l⟩ := v
      rw [hm] at h
      cases h
      exact ⟨o, rfl, _, _, _, _, _, l, renderModule_ctreeLowered_eq t c,
        sexpWatFullExec_ctreeWaxText t c, ctree_fields t c, Bridge.toTargetModule_toCoreModule hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback
