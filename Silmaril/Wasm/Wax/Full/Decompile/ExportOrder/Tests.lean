module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Export order on the two-export constant-global module

`gConstI32 b` (`Param.GlobalConst`) is one immutable `i32` global `g_0 = b` and one function
`f_0` returning it. The two modules here are it with two exports, in either order:
* `gConstI32Exp b (some "g")` (`Param.GlobalConstExp`): `["g" ↦ global 0, "run" ↦ func 0]`, the
  field order (the global precedes the function). It passes the export check, and production
  `decompile` accepts it (`b = 7`);
* `gExpRev b`: `["run" ↦ func 0, "g" ↦ global 0]`. Production `decompile` rejects it with
  `"export order not reproducible by field order"`. Its field-order reordering is
  `gConstI32Exp b (some "g")`.

The two modules are different Core modules, and at `b = 7` their encoder outputs differ
(`encode_rev_ne_fwd`); nothing here claims they are equivalent. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportOrderTests

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.Param

def gExport : Export := ⟨"g", .global ⟨⟨0, by decide⟩⟩⟩
def runExport : Export := ⟨"run", .func ⟨⟨0, by decide⟩⟩⟩

/-- The same exports, function first. -/
def gExpRev (b : BitVec 32) : Wasm.Module := { gConstI32 b with exports := [runExport, gExport] }

theorem fieldTargets_gExp (b : BitVec 32) :
    fieldTargets (gExpRev b) = [gExport.index, runExport.index] := rfl

theorem fieldTargets_nodup (b : BitVec 32) : (fieldTargets (gExpRev b)).Nodup := by
  rw [fieldTargets_gExp]
  decide

theorem lowered_fwd (b : BitVec 32) :
    Convert.loweredExports (gConstI32Exp b (some "g")) (nfi (gConstI32Exp b (some "g")))
      (ngi (gConstI32Exp b (some "g"))) = [gExport, runExport] :=
  rfl

theorem lowered_rev (b : BitVec 32) :
    Convert.loweredExports (gExpRev b) (nfi (gExpRev b)) (ngi (gExpRev b)) = [gExport, runExport] :=
  rfl

theorem fwd_inFieldOrder (b : BitVec 32) : ExportsInFieldOrder (gConstI32Exp b (some "g")) :=
  (exportsInFieldOrder_iff _).mpr (lowered_fwd b)

theorem rev_not_inFieldOrder (b : BitVec 32) : ¬ExportsInFieldOrder (gExpRev b) := by
  rw [exportsInFieldOrder_iff, lowered_rev]
  show ¬[gExport, runExport] = [runExport, gExport]
  decide

/-- `[g, run]` decompiles. -/
theorem decompile_fwd_isOk : (Convert.decompile (gConstI32Exp 7 (some "g"))).isOk = true := by
  with_unfolding_all rfl

/-- `[run, g]` is rejected, for every `b`, by the necessity theorem alone. -/
theorem decompile_rev_ne_ok (b : BitVec 32) (d : Wax.Full.Module Wax.Full.Loc) :
    Convert.decompile (gExpRev b) ≠ .ok d :=
  decompile_ne_ok_of_not_inFieldOrder (rev_not_inFieldOrder b) d

/-- The exact rejection, with production's message. -/
theorem decompile_rev (b : BitVec 32) :
    Convert.decompile (gExpRev b) =
      .error (.outOfDomain "export order not reproducible by field order") := by
  with_unfolding_all rfl

/-- Every export of `[run, g]` targets a field, so `loweredExports` reorders it. -/
theorem rev_targets (b : BitVec 32) :
    ∀ e ∈ (gExpRev b).exports, e.index ∈ fieldTargets (gExpRev b) := by
  rw [fieldTargets_gExp]
  show ∀ e ∈ [runExport, gExport], e.index ∈ [gExport.index, runExport.index]
  decide

theorem rev_lowered_perm (b : BitVec 32) :
    (Convert.loweredExports (gExpRev b) (nfi (gExpRev b)) (ngi (gExpRev b))).Perm
      (gExpRev b).exports :=
  loweredExports_perm _ (fieldTargets_nodup b) (rev_targets b)

/-- The field-order reordering of `[run, g]` is `[g, run]`. -/
theorem withFieldOrderExports_rev (b : BitVec 32) :
    withFieldOrderExports (gExpRev b) = gConstI32Exp b (some "g") := by
  simp only [withFieldOrderExports, lowered_rev]
  rfl

/-- `[run, g]` is a permutation of the representable `[g, run]`. -/
theorem rev_perm_fwd (b : BitVec 32) :
    (gExpRev b).exports.Perm (gConstI32Exp b (some "g")).exports :=
  List.Perm.swap _ _ _

theorem rev_ne_fwd (b : BitVec 32) : gExpRev b ≠ gConstI32Exp b (some "g") := by
  intro h
  have := congrArg Wasm.Module.exports h
  simp [gExpRev, gConstI32Exp, gExport, runExport] at this

/-- At `b = 7`, the two modules' encoder outputs differ. -/
theorem encode_rev_ne_fwd :
    (Binaryen.Exe.encodeModule? (gExpRev 7)).toOption ≠
      (Binaryen.Exe.encodeModule? (gConstI32Exp 7 (some "g"))).toOption := by
  decide +kernel

end Silmaril.Wasm.Wax.Full.Decompile.ExportOrderTests
