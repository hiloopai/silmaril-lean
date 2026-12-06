module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxWat

@[expose] public section

/-! # Proofs: the exact layout of Wax's rendering of a lowered operator tree

The production renderer lays out each body instruction of `treeLowered t e` as one line at depth
1, its `plain` text: `fillLines 1 (items s)` is the single line `s` for every leaf and operator
text. That is a finite check over the two parameters and the 2 × 13 integer operators, decided
by the kernel. The header lines are the production `recLines` and `funcHeadLines` of the fixed
type and function head, which depend only on `t`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target

theorem localName_zero : Decompile.Convert.localName 0 = "x_0" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Decompile.Convert.localName 1 = "x_1" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem leaf_line (k : Fin 2) :
    Wat.instrLines 1 (.localGet (.id (Decompile.Convert.localName k.val))) =
      .ok [bodyLine (.localGet (.id (Decompile.Convert.localName k.val)))] := by
  match k with
  | ⟨0, _⟩ => simp only [localName_zero]; rfl
  | ⟨1, _⟩ => simp only [localName_one]; rfl

theorem op_line (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Wat.instrLines 1 (.binOp (tnum t o)) = .ok [bodyLine (.binOp (tnum t o))] := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

theorem lines_append (d : Nat) : ∀ a b : List TInstr,
    Wat.instrsLines d (a ++ b) =
      (do let x ← Wat.instrsLines d a; let y ← Wat.instrsLines d b; pure (x ++ y))
  | [], b => by simp [Wat.instrsLines]
  | i :: a, b => by
    simp only [List.cons_append, Wat.instrsLines, lines_append d a b]
    cases Wat.instrLines d i <;> cases Wat.instrsLines d a <;> cases Wat.instrsLines d b <;>
      simp [bind, Except.bind, pure, Except.pure, List.append_assoc]

theorem body_lines (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, Wat.instrsLines 1 (e.tcode t) = .ok ((e.tcode t).map bodyLine)
  | .param k => by
    simp only [OpTree.tcode, Wat.instrsLines]
    rw [leaf_line k]
    rfl
  | .bin o a b => by
    simp only [OpTree.tcode, lines_append, body_lines t a, body_lines t b]
    simp only [Wat.instrsLines, op_line t o]
    simp [bind, Except.bind, pure, Except.pure, List.map_append]

theorem renderModule_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Wat.renderModule .plain (treeLowered t e) = .ok (waxText t e) := by
  have hne : (e.tcode t).isEmpty = false := by
    cases e <;> simp [OpTree.tcode]
  unfold Wat.renderModule
  simp only [OpTreeWaxWat.noIf_tree, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    OpTreeWaxWat.expandChecked_tree, OpTreeWaxWat.declareRefs_tree, OpTreeWaxWat.aliases_tree,
    bind, Except.bind, pure, Except.pure]
  simp [treeLowered, Wat.fieldLines, hne, body_lines, bind, Except.bind, pure, Except.pure,
    List.mapM_cons, List.mapM_nil, Except.map, waxText, waxLines, waxHeader, treeTypes,
    treeTypeUse]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText
