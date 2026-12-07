module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeWatBody
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCompileWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDCompileWat

@[expose] public section

/-! # Proofs: the `LFn` Wax → WAT image

* `lBody f`: the `LFn` body as a `WatBody`, from `LTreeWatBody`'s lemmas.
  `bLowered (lBody f) = lLowered f` and `bCore (lBody f) = lMod f`.
* `textCore_renderModule_lLowered`: `BodyWat`'s read-back, at `lBody f`.
* `occInstr_lwax`, `occModule_lAst` and `compileWat_render_l`: the `compileWat` seam, from
  `sourcePrefix_l`, `lowerL_of` and `compileWat_of_parse_lower`.
* `lFn_inNumeric` and `lMod_canonicalReadback`: canonical Core WAT read-back.
* `compileWat_textCore_l`: the composition.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## The read-back -/

/-- The `LFn` body as a `WatBody`. -/
def lBody (f : LFn) : WatBody where
  t := f.t
  nl := f.nl
  B := lTcode f
  T := lToks f
  C := lBodyCode f
  bounded := f.bounded
  flat := LTreeWatBody.flatAt_lTcode f
  fixed := LTreeWatBody.bodyFixed_lTcode f
  ne := LTreeWatBody.lTcode_ne f
  toks := LTreeWatBody.flatAtoms_lTcode f
  atoms := LTreeWatBody.lToks_atoms f
  hints := fun R => OpTreeWaxContext.hints_quiet R _ _ (LTreeWatBody.lToks_quiet f)
  read := fun I hI => LTreeWatBody.lexpr I f hI

theorem bLowered_lBody (f : LFn) : bLowered (lBody f) = lLowered f := rfl

theorem bCore_lBody (f : LFn) : bCore (lBody f) = lMod f := by
  rw [ParamLFnResolve.lMod_eq]; rfl

theorem textCore_renderModule_lLowered (f : LFn) {s : String}
    (hs : Wat.renderModule .plain (lLowered f) = .ok s) :
    CoreWat.textCore s = some (lMod f) := by
  rw [← bCore_lBody]
  exact BodyWat.textCore_renderModule_bLowered (lBody f) (by rw [bLowered_lBody]; exact hs)

/-! ## The `compileWat` seam -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat (occInstrs_nil)

theorem occInstr_lwax {n : Nat} : ∀ e : LTree n, occInstr e.wax = []
  | .local k => by
    simp [LTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .bin o a b => by
    simp only [LTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, occInstr_lwax a, occInstr_lwax b]

theorem occInstr_lStmt {n : Nat} (t : Silmaril.Wasm.IntType) :
    ∀ s : LStmt n, occInstr (s.wax t) = []
  | .decl k => by
    simp [LStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occOptInstr]
  | .set k a => by
    simp [LStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc, occInstr_lwax a]
  | .value e => occInstr_lwax e

theorem occModule_lAst (f : LFn) : occModule (xtreesAstL [("run", f.toX)]) = [] := by
  rw [ast_l]
  have hb : occInstrs ((lStmts f).map (LStmt.wax f.t)) = [] := occInstrs_nil _ fun i hi => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hi
    exact occInstr_lStmt f.t s
  simp [boundModuleAst, occModule, occLocatedFields, occLocatedField, occField, Convert.L,
    Located.noLoc, occAttrs, occAttr, Convert.stringAttr, occOptInstr, occInstr, occDesc,
    Convert.mk, Instr.noLoc, Instr.ofDesc, hb]

theorem compileWat_render_l (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) :
    ∃ s, Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (lLowered f)).mapError .encode := by
  obtain ⟨s, p, -, hr, hp, hs⟩ := sourcePrefix_l f
  exact ⟨s, hr, compileWat_of_parse_lower hp (openConds_of_sameUpToLoc hs (occModule_lAst f))
    (lowerL_of f hwr hwd her hed p hs)⟩

/-! ## Canonical Core -/

theorem ltree_inNumeric {n : Nat} (t : Silmaril.Wasm.IntType) :
    ∀ e : LTree n, (e.toX t).InNumeric = true
  | .local _ => rfl
  | .bin _ a b => by
    simp [LTree.toX, XTree.InNumeric, ltree_inNumeric t a, ltree_inNumeric t b]

theorem lFn_inNumeric (f : LFn) : f.toX.InNumeric = true := by
  simp only [XFnL.InNumeric, LFn.toX, Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨?_, ltree_inNumeric f.t f.e⟩
  rintro _ ⟨w, -, rfl⟩
  exact ltree_inNumeric f.t w.2

theorem lMod_canonicalReadback (f : LFn) :
    Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (lMod f) = some (lMod f) :=
  xtreesModL_numeric_canonicalReadback [("run", f.toX)] (by simp)
    (by simp [lFn_inNumeric]) (by simp; decide)
    (by intro p hp; simp at hp; subst hp; simpa [LFn.toX] using f.bounded)

/-! ## The composition -/

theorem compileWat_textCore_l (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) :
    ∃ s text, Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok text ∧
      CoreWat.textCore text = some (lMod f) ∧
      Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (lMod f) = some (lMod f) := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_l f hwr hwd her hed
  obtain ⟨chunks, -, -, hl⟩ := renderModule_bLowered (lBody f)
  rw [bLowered_lBody] at hl
  refine ⟨s, bWatText (lBody f) chunks, decompile_l f, hr, ?_,
    textCore_renderModule_lLowered f hl, lMod_canonicalReadback f⟩
  rw [hc, hl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip
