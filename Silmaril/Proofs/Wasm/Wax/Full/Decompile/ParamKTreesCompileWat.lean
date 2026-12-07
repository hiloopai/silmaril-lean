module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBridge

@[expose] public section

/-! # Proofs: production `compileWat` on the rendered KTree profile -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem occInstr_kwax {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, occInstr c.wax = []
  | .param k => by
    simp [KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .lit b => by
    cases t <;> simp only [KTree.wax, litWax, signed, ascribed] <;> split <;>
      simp [Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .bin o a b => by
    simp only [KTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, occInstr_kwax a, occInstr_kwax b]
  | .call j a b => by
    simp [KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occInstrs,
      occInstr_kwax a, occInstr_kwax b]

theorem occField_fn (i : Nat) (f : KFn) (name : String) :
    occLocatedField (ktreeFnField i f name) = [] := by
  simp [ktreeFnField, Convert.L, Located.noLoc, occLocatedField, occField, occInstrs,
    occInstr_kwax, occAttrs, occAttr, Convert.stringAttr, occOptInstr, Convert.mk, Instr.noLoc,
    Instr.ofDesc, occInstr, occDesc]

theorem occFields_fns (fs : List (String × KFn)) (k : Nat) :
    occLocatedFields ((fs.zipIdx k).map fun (p, i) => ktreeFnField i p.2 p.1) = [] := by
  induction fs generalizing k with
  | nil => rfl
  | cons p fs ih =>
    simp only [List.zipIdx_cons, List.map_cons, occLocatedFields, occField_fn, ih,
      List.nil_append]

theorem occModule_ktreesAst (fs : List (String × KFn)) : occModule (ktreesAst fs) = [] := by
  simp only [occModule, ktreesAst, occLocatedFields]
  rw [occFields_fns]
  simp [binTypeField, Convert.L, Located.noLoc, occLocatedField, occField]

/-- Production `compileWat` on the rendered profile is Wax's native rendering of the lowered
model. -/
theorem compileWat_render (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true) (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (ktreesLowered fs)).mapError .encode := by
  obtain ⟨s, p, hr, hp, hsame⟩ := parseString_render_ktreesAst fs
  have hL := lowerKTrees_of_ktreesElabsTo fs hnd
    (fun q hq => by
      have := KTreesLowerBridge.depth_le_elabDepth q.2.2; have := hd q hq
      simp only [Lower.dispatchFuel]; omega)
    (ktreesElabsTo_of_depth fs hcalls fun q hq => Nat.le_succ_of_le (hd q hq))
  exact ⟨s, hr, compileWat_of_parse_lower hp
    (openConds_of_sameUpToLoc hsame (occModule_ktreesAst fs)) (hL p hsame)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat
