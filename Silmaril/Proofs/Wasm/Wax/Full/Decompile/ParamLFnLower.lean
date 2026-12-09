module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerDriver

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: `Task.lowerL` from the declared-local driver seam

`out_l` identifies `lowerModule_dlBody`'s module with `lLowered f`; it is `DLowerAt.out_d` with
`dlLocals`/`lTcode`. `lowerL_of` composes #9421's `ast_l_dlBody` with #9386's
`lowerModule_dlBody`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP

theorem out_l (f : LFn) (remap : String → String) (hremap : remap "t_0" = "t_0") :
    ({ name := none,
        fields := [boundTypesField f.t remap,
          boundFuncOut f.t remap (dlLocals f.t f.nl) (lTcode f)] } :
      Target.Text.Module) = lLowered f := by
  cases ht : f.t <;> simp [ht, boundTypesField, boundFuncOut, lLowered, Lower.recType,
    Lower.index,
    Lower.funcType, treeSign, typeName_zero, funcName_zero, localName_zero', localName_one'] <;>
    refine ⟨?_, rfl, hremap, ?_⟩ <;>
    first
    | with_unfolding_all rfl
    | simp [Convert.L, Located.noLoc, Lower.valType, tval, Convert.numType, Convert.ident]

/-- **`Task.lowerL`** for rotation-free writes and value within the production fuel. -/
theorem lowerL_of (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) : Task.lowerL f := by
  intro p hp
  rw [ast_l_dlBody] at hp
  rw [lowerModule_dlBody f.t f.nl _ f.e
    (fun w hw => by
      simp only [List.mem_map] at hw; obtain ⟨w', hw', rfl⟩ := hw; exact hwr w' hw')
    (fun w hw => by
      simp only [List.mem_map] at hw; obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨w'.1.isLt, hwd w' hw'⟩)
    her hed p hp]
  exact congrArg Except.ok (out_l f _ (remap_t0 f.t _))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnLower
