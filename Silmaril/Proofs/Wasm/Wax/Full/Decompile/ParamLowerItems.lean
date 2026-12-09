module

public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

/-! # Proofs: the decompiler witnesses hold no statement-level conditional

Each proof applies `Conditions.instrItems_mk_eq_nil` node by node: by cases for an
integer literal, and by induction for an operator tree. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions Silmaril.Wasm.Wax.Full.Decompile

private theorem ord_nil (d : InstrDesc Loc) (hd : ∀ c th el, d ≠ .ifAnnotation c th el)
    (h : ∀ c ∈ instrChildren d, instrItems c = []) : instrItems (Convert.mk d) = [] :=
  instrItems_mk_eq_nil d _ _ hd h

theorem intLit_instrItems (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    instrItems (Convert.intLit t b) = [] := by
  have hint (s : String) : instrItems (Convert.mk (.int s)) = [] :=
    ord_nil _ (by intro _ _ _ h; cases h) (by simp [instrChildren])
  have hlit : instrItems (if b.toInt < 0 then
      Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat))) = [] := by
    split
    · exact ord_nil _ (by intro _ _ _ h; cases h) (by simp [instrChildren, hint])
    · exact hint _
  cases t
  · exact hlit
  · refine ord_nil _ (by intro _ _ _ h; cases h) ?_
    simp only [instrChildren, List.mem_singleton]
    rintro c rfl
    exact hlit

theorem OpTree.wax_instrItems (e : OpTree) : instrItems e.wax = [] := by
  induction e with
  | param k =>
    exact ord_nil _ (by intro _ _ _ h; cases h) (by simp [instrChildren])
  | bin o a b iha ihb =>
    simp only [OpTree.wax, binBody]
    split
    · exact ord_nil _ (by intro _ _ _ h; cases h)
        (by simp [instrChildren]; exact ⟨iha, ihb⟩)
    · exact ord_nil _ (by intro _ _ _ h; cases h) (by
        simp only [instrChildren, List.mem_append, List.mem_singleton]
        rintro c ((rfl) | rfl)
        · exact ord_nil _ (by intro _ _ _ h; cases h)
            (by simp [instrChildren]; exact iha)
        · exact ihb)
theorem constAst_body_instrItems (b : BitVec 32) :
    [Convert.intLit .i32 b].flatMap instrItems = [] := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact intLit_instrItems .i32 b

theorem treeField_body_instrItems (e : OpTree) : [e.wax].flatMap instrItems = [] := by
  simp [OpTree.wax_instrItems]
theorem constAst_funcBodies_instrItems (b : BitVec 32) :
    ∀ f ∈ constAst b, ∀ n ty sig ls body attrs,
      f.desc = .func n ty sig (ls, body) attrs → body.flatMap instrItems = [] := by
  intro f hf n ty sig ls body attrs hd
  simp only [constAst, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp only [Convert.L, Located.noLoc] at hd <;> cases hd
  exact constAst_body_instrItems b
theorem treeAst_funcBodies_instrItems (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∀ f ∈ treeAst t e, ∀ n ty sig ls body attrs,
      f.desc = .func n ty sig (ls, body) attrs → body.flatMap instrItems = [] := by
  intro f hf n ty sig ls body attrs hd
  simp only [treeAst, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp only [treeField, Convert.L, Located.noLoc] at hd <;> cases hd
  exact treeField_body_instrItems e
end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems
