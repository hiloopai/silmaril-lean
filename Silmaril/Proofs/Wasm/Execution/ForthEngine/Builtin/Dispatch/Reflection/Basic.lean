module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms

/-! # Inverting balanced dispatch without assumptions about provider determinism -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {selector fallback : Expr} {arms : List Expr} {id : BitVec 32} {r : Result}

private def test (selector : Expr) (cut : Cell) : Expr :=
  selector ++ [.intConst .i32 cut, .intRelOp .i32 (.lt .unsigned)]

private theorem test_forced (cut : Cell)
    (read : ∀ rest, Forced P host ⟨s, f, expression selector ++ rest⟩
      ⟨s, f, constI32 id :: rest⟩) (rest : List Admin) :
    Forced P host ⟨s, f, expression (test selector cut) ++ rest⟩
      ⟨s, f, constI32 (bool32 (decide (id.toNat < cut.toNat))) :: rest⟩ := by
  rw [test, expression, List.map_append, List.append_assoc]
  apply (read _).trans
  exact Forced.head (vs := []) (args := [.i32 id, .i32 cut]) (rest := rest)
    (i := .intRelOp .i32 (.lt .unsigned)) (is := [constI32 (bool32 (decide (id.toNat < cut.toNat)))])
    (by decide) trivial (.numeric .intRelOp)

private theorem emit_branch (selector : Expr) (body : Nat → Expr) (cut : Cell) (l r : Tree) :
    (Tree.branch cut l r).emit selector body =
      Step.branch (test selector cut) (l.emit selector body) (r.emit selector body) := by
  simp [Tree.emit, Step.branch, test]

private theorem tree_reflect (tree : Tree) {body : Nat → Expr}
    (read : ∀ rest, Forced P host ⟨s, f, expression selector ++ rest⟩ ⟨s, f, constI32 id :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (body (tree.select id))⟩) :
    ResultExits P host 1 ⟨s, f, expression (tree.emit selector body)⟩ ∧
    ∀ t g (r : Result), Steps P host ⟨s, f, expression (tree.emit selector body)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (body (tree.select id))⟩ ⟨t, g, r.toAdmin⟩ := by
  induction tree with
  | leaf => exact ⟨leaf, fun _ _ _ => Iff.rfl⟩
  | branch cut left right il ir =>
    let k := bool32 (decide (id.toNat < cut.toNat))
    let chosen := if k = 0 then right.emit selector body else left.emit selector body
    have child : ResultExits P host 1 ⟨s, f, expression chosen⟩ ∧
        ∀ t g (r : Result), Steps P host ⟨s, f, expression chosen⟩ ⟨t, g, r.toAdmin⟩ ↔
          Steps P host ⟨s, f, expression (body ((Tree.branch cut left right).select id))⟩
            ⟨t, g, r.toAdmin⟩ := by
      by_cases below : id.toNat < cut.toNat <;> simp [chosen, k, bool32, Tree.select, below] at leaf ⊢
      · exact il leaf
      · exact ir leaf
    rw [emit_branch]
    refine ⟨Guard.forced_exits (test_forced cut read) child.1, ?_⟩
    intro t g r
    exact (Guard.forced_iff (test_forced cut read) child.1).trans (child.2 t g r)

private theorem selected (fallback : Expr) (id : BitVec 32) (bound : arms.length < 2 ^ 32) :
    arms.toArray[(plan arms.length).select id]?.getD fallback = arms[id.toNat]?.getD fallback := by
  simp only [plan_select id bound, List.getElem?_toArray]
  by_cases outside : arms.length ≤ id.toNat
  · rw [min_eq_right outside, List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_none outside]
  · rw [min_eq_left (by omega)]

theorem reflect (bound : arms.length < 2 ^ 32)
    (read : ∀ rest, Forced P host ⟨s, f, expression selector ++ rest⟩ ⟨s, f, constI32 id :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩) :
    ResultExits P host 1 ⟨s, f, expression (emit selector arms fallback)⟩ ∧
    ∀ t g (r : Result), Steps P host ⟨s, f, expression (emit selector arms fallback)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [← selected fallback id bound] at leaf ⊢
  exact tree_reflect (plan arms.length)
    (body := fun i => arms.toArray[i]?.getD fallback) read leaf

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs
