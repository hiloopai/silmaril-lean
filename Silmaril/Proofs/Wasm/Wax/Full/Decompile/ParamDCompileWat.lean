module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCompileWat

@[expose] public section

/-! # Proofs: production `compileWat` on the rendered declared-local profile

* `occInstr_dStmt` and `occInstrs_nil`: no statement of a declared-local body carries a
  condition. The `set` case uses `OpTreeCompileWat.occInstr_wax`.
* `occModule_dAst`: so the decompiled AST, the bound shell around `dStmts f` (`ast_d`), has none.
* `compileWat_render_d`: `sourcePrefix_d`'s render and parse, `lowerD_of`'s lowering, and the
  shared seam `compileWat_of_parse_lower`.
* `opTree_inNumeric` and `dMod_canonicalReadback`: every `DFn` function is in
  `XTree.InNumeric`, so `dMod f` round-trips through canonical Core WAT by
  `xtreesModL_numeric_canonicalReadback`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat (occInstr_wax)

theorem occInstr_dStmt (t : Silmaril.Wasm.IntType) : ∀ s : DStmt, occInstr (s.wax t) = []
  | .decl k => by
    simp [DStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occOptInstr]
  | .set k a => by
    simp [DStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occInstr_wax a]
  | .read k => by
    simp [DStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]

theorem occInstrs_nil : ∀ l : List (Instr Loc), (∀ i ∈ l, occInstr i = []) → occInstrs l = []
  | [], _ => rfl
  | i :: is, h => by
    simp only [occInstrs, h i (List.mem_cons_self ..), List.nil_append]
    exact occInstrs_nil is fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem occModule_dAst (f : DFn) : occModule (xtreesAstL [("run", f.toX)]) = [] := by
  rw [ast_d]
  have hb : occInstrs ((dStmts f).map (DStmt.wax f.t)) = [] := occInstrs_nil _ fun i hi => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hi
    exact occInstr_dStmt f.t s
  simp [boundModuleAst, occModule, occLocatedFields, occLocatedField, occField, Convert.L,
    Located.noLoc, occAttrs, occAttr, Convert.stringAttr, occOptInstr, occInstr, occDesc,
    Convert.mk, Instr.noLoc, Instr.ofDesc, hb]

theorem compileWat_render_d (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) :
    ∃ s, Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (dLowered f)).mapError .encode := by
  obtain ⟨s, p, -, hr, hp, hs⟩ := sourcePrefix_d f
  exact ⟨s, hr, compileWat_of_parse_lower hp (openConds_of_sameUpToLoc hs (occModule_dAst f))
    (lowerD_of f hwr hwd p hs)⟩

theorem opTree_inNumeric (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, (e.toX t).InNumeric = true
  | .param _ => rfl
  | .bin _ a b => by
    simp [OpTree.toX, XTree.InNumeric, opTree_inNumeric t a, opTree_inNumeric t b]

theorem dFn_inNumeric (f : DFn) : f.toX.InNumeric = true := by
  simp only [XFnL.InNumeric, DFn.toX, Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨?_, rfl⟩
  rintro _ ⟨w, -, rfl⟩
  exact opTree_inNumeric f.t w.2

theorem dMod_canonicalReadback (f : DFn) :
    Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (dMod f) = some (dMod f) :=
  xtreesModL_numeric_canonicalReadback [("run", f.toX)] (by simp)
    (by simp [dFn_inNumeric]) (by simp; decide)
    (by intro p hp; simp at hp; subst hp; simpa [DFn.toX] using f.bounded)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat
