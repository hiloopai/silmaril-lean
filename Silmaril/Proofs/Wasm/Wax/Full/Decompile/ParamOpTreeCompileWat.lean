module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Reloc.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the direct Wax-to-text endpoint on the operator-tree family

* `occInstr_wax` and `occModule_treeAst`: the canonical operator-tree AST has no conditions, by
  induction on the tree through both shapes of `binBody` (an infix `binOp`, or the `rotl` and
  `rotr` method call).
* `openConds_of_reloc`: a parsed module `p` with `relocModule Loc.dummy p = treeAst t e` has no
  open conditions, by `occModule_reloc_eq_nil`.
* `compileWat_render_treeAst_of`: production `compileWat {} .plain` on the decompiler's rendered
  source is Wax's own `Wat.renderModule .plain` of `treeLowered t e`, under `Task.lowerTree t e`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions

theorem occInstr_wax : ∀ e : OpTree, occInstr e.wax = []
  | .param k => by
    simp [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .bin o a b => by
    simp only [OpTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, occInstr_wax a, occInstr_wax b]

theorem occModule_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    occModule (treeAst t e) = [] := by
  simp [treeAst, treeField, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occInstr_wax, occAttrs, occAttr, Convert.stringAttr,
    occOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]

theorem openConds_of_reloc {t : Silmaril.Wasm.IntType} {e : OpTree} {p : Module Loc}
    (h : relocModule Loc.dummy p = treeAst t e) : Pipeline.openConds p = [] := by
  rw [Pipeline.openConds, collect_eq_occModule]
  exact (occModule_reloc_eq_nil Loc.dummy p).mp (by rw [h]; exact occModule_treeAst t e)

theorem compileWat_render_treeAst_of (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (treeLowered t e)).mapError .encode := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_treeAst t e
  refine ⟨s, hr, ?_⟩
  have hsame : SameUpToLoc p (treeAst t e) :=
    (sameUpToLoc_iff Loc.dummy).mpr (by rw [hrel, ← hrel, relocModule_relocModule])
  have hlow : Lower.lowerModule p = .ok (treeLowered t e) := hL p hsame
  have hconds := openConds_of_reloc hrel
  have hbytes : parseBytes s.toUTF8 = .ok p := hp
  unfold Pipeline.compileWat
  simp only [frontEnd, hbytes, specialize, Except.mapError, bind, Except.bind, hconds,
    List.isEmpty_nil, ↓reduceIte]
  show Pipeline.toWat {} .plain p = _
  unfold Pipeline.toWat
  have hopts : Pipeline.moduleOptions {} = ({} : Lower.ModuleOptions) := rfl
  rw [hopts, hlow]
  rfl

theorem sharedPoint_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hL : Task.lowerTree t e) :
    ∃ s p, Render.render (treeAst t e) = .ok s ∧ parseString s = .ok p ∧
      Lower.lowerModule p = .ok (treeLowered t e) ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (treeLowered t e)).mapError .encode ∧
      RoundTrip.compileCore p = .ok (treeMod t (e.code t)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_treeAst t e
  have hsame : SameUpToLoc p (treeAst t e) :=
    (sameUpToLoc_iff Loc.dummy).mpr (by rw [hrel, ← hrel, relocModule_relocModule])
  have hlow : Lower.lowerModule p = .ok (treeLowered t e) := hL p hsame
  obtain ⟨s', hr', hc⟩ := compileWat_render_treeAst_of t e hL
  rw [hr] at hr'
  cases hr'
  refine ⟨s, p, hr, hp, hlow, hc, ?_⟩
  rw [compileCore_eq, hlow]
  exact resolveToCore_treeLowered t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat
