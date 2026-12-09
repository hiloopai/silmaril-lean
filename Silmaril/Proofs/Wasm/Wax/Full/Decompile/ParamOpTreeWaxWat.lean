module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

@[expose] public section

/-! # Proofs: Wax's own WAT renderer succeeds on every lowered operator-tree module

`Wat.renderModule .plain` runs these stages, and each succeeds on `treeLowered t e`:
* the plain-mode `(@if …)` refusal: there is no `ifAnnotation` in the preorder of the body;
* `SugarExpand.expandChecked`: the identity;
* `Resolve.declareRefs`: the identity, since the body has no `ref.func`;
* `Aliases.expand`: the identity, with no alias definitions;
* `fieldLines .plain 0`: the type field is `pure`, and the function field's only fallible part,
  `instrsLines 1` on the body, succeeds because `plain` is `pure` on `local.get` and `binOp`.

The small `tcode` lemmas (append, preorder, sugar, check, `refFuncs`) are local copies of facts
proved privately in `OpTreeResolve`'s proof module, which another topic may not import.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target

theorem preorder_append {R : Target.Spelling} : ∀ a b : List (Target.Instr R),
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b
  | [], b => rfl
  | i :: a, b => by simp [Target.preorderList, preorder_append a b]

theorem preorder_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    Target.preorderList (e.tcode t) = e.tcode t
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, preorder_append, preorder_tcode t a, preorder_tcode t b]
    rfl

theorem mem_tcode (t : Silmaril.Wasm.IntType) : ∀ (e : OpTree), ∀ i ∈ e.tcode t,
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op)
  | .param k, i, h => by simp [OpTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [OpTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_tcode t a i h
    · exact mem_tcode t b i h
    · exact Or.inr ⟨_, h⟩

theorem refFuncs_tcode (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, Resolve.refFuncs (e.tcode t) = []
  | .param k => rfl
  | .bin o a b => by
    have ha := refFuncs_tcode t a
    have hb := refFuncs_tcode t b
    simp only [Resolve.refFuncs, preorder_tcode] at ha hb ⊢
    simp [OpTree.tcode, List.filterMap_append, ha, hb]

theorem sugar_instrs_append : ∀ a b : List Target.TInstr,
    SugarExpand.instrs (a ++ b) = SugarExpand.instrs a ++ SugarExpand.instrs b
  | [], b => rfl
  | i :: a, b => by
    simp only [List.cons_append, SugarExpand.instrs, sugar_instrs_append a b, List.append_assoc]

theorem sugar_tcode (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, SugarExpand.instrs (e.tcode t) = e.tcode t
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, sugar_instrs_append, sugar_tcode t a, sugar_tcode t b]
    rfl

theorem check_append : ∀ a b : List Target.TInstr,
    SugarExpand.checkInstrs (a ++ b) = (do SugarExpand.checkInstrs a; SugarExpand.checkInstrs b)
  | [], b => by simp [SugarExpand.checkInstrs]
  | i :: a, b => by
    simp only [List.cons_append, SugarExpand.checkInstrs, check_append a b, bind_assoc]

theorem check_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    SugarExpand.checkInstrs (e.tcode t) = .ok ()
  | .param k => rfl
  | .bin o a b => by
    simp only [OpTree.tcode, check_append, check_tcode t a, check_tcode t b]
    rfl

theorem expandChecked_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    SugarExpand.expandChecked (treeLowered t e) = .ok (treeLowered t e) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, treeLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_tcode]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_tcode]

theorem declareRefs_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Resolve.declareRefs (treeLowered t e) = treeLowered t e := by
  simp [Resolve.declareRefs, treeLowered, Resolve.fieldImports, refFuncs_tcode]

theorem aliases_instrs_append (ds : Aliases.Defs) : ∀ a b : List TInstr,
    Aliases.instrs ds (a ++ b) =
      (do let x ← Aliases.instrs ds a; let y ← Aliases.instrs ds b; pure (x ++ y))
  | [], b => by simp [Aliases.instrs]
  | i :: a, b => by
    simp only [List.cons_append, Aliases.instrs, aliases_instrs_append ds a b]
    cases Aliases.instr ds i <;> cases Aliases.instrs ds a <;> cases Aliases.instrs ds b <;> rfl

theorem aliases_instrs_tcode (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    ∀ e : OpTree, Aliases.instrs ds (e.tcode t) = .ok (e.tcode t)
  | .param k => by simp [OpTree.tcode, Aliases.instrs, Aliases.instr]; rfl
  | .bin o a b => by
    simp only [OpTree.tcode, aliases_instrs_append, aliases_instrs_tcode t ds a,
      aliases_instrs_tcode t ds b]
    simp [Aliases.instrs, Aliases.instr]; rfl

theorem aliases_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Aliases.expand (treeLowered t e) = .ok (treeLowered t e) := by
  cases t <;>
    simp [Aliases.expand, treeLowered, Aliases.field, Aliases.typeUse, Aliases.subType,
      Aliases.funcType, Aliases.valType, Aliases.valTypeFuel, aliases_instrs_tcode, tval, bind,
      Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem lines_append (d : Nat) : ∀ a b : List TInstr,
    Wat.instrsLines d (a ++ b) =
      (do let x ← Wat.instrsLines d a; let y ← Wat.instrsLines d b; pure (x ++ y))
  | [], b => by simp [Wat.instrsLines]
  | i :: a, b => by
    simp only [List.cons_append, Wat.instrsLines, lines_append d a b]
    cases Wat.instrLines d i <;> cases Wat.instrsLines d a <;> cases Wat.instrsLines d b <;>
      simp [bind, Except.bind, pure, Except.pure, List.append_assoc]

theorem lines_tcode (t : Silmaril.Wasm.IntType) (d : Nat) :
    ∀ e : OpTree, ∃ ls, Wat.instrsLines d (e.tcode t) = .ok ls
  | .param k => by
    simp [OpTree.tcode, Wat.instrsLines, Wat.instrLines, Wat.plain]; exact ⟨_, rfl⟩
  | .bin o a b => by
    obtain ⟨la, ha⟩ := lines_tcode t d a
    obtain ⟨lb, hb⟩ := lines_tcode t d b
    simp only [OpTree.tcode, lines_append, ha, hb]
    simp [Wat.instrsLines, Wat.instrLines, Wat.plain, bind, Except.bind, pure, Except.pure]

theorem noIf_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (treeLowered t e).fields.any Wat.hasIfAnnotation = false := by
  simp only [treeLowered, List.any_cons, List.any_nil, Wat.hasIfAnnotation, preorder_tcode,
    Bool.or_false, Bool.false_or]
  rw [List.any_eq_false]
  intro i hi
  rcases mem_tcode t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ <;> simp

theorem renderModule_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ s, Wat.renderModule .plain (treeLowered t e) = .ok s := by
  obtain ⟨ls, hls⟩ := lines_tcode t 1 e
  have hne : (e.tcode t).isEmpty = false := by
    cases e <;> simp [OpTree.tcode]
  unfold Wat.renderModule
  simp only [noIf_tree, Bool.and_false, Bool.false_eq_true, ↓reduceIte, expandChecked_tree,
    declareRefs_tree, aliases_tree, bind, Except.bind, pure, Except.pure]
  simp [treeLowered, Wat.fieldLines, hne, hls, bind, Except.bind, pure, Except.pure,
    List.mapM_cons, List.mapM_nil, Except.map]

theorem compileWat_ok_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hL : Task.lowerTree t e) :
    ∃ s txt, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok txt ∧
      Wat.renderModule .plain (treeLowered t e) = .ok txt := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_treeAst_of_lowerTree t e hL
  obtain ⟨txt, ht⟩ := renderModule_tree t e
  refine ⟨s, txt, hr, ?_, ht⟩
  rw [hc, ht]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat
