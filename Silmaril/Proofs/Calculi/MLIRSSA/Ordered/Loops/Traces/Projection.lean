module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Compiler

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)
open SSA.TypeModel

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {X Y Z W : Type}

private theorem project_bind {t : Tree (Reply M) X} {u : Set X} {k : X → Tree (Reply M) Y}
    {p : X → Set Y} (h : outputs M t = u) (next : ∀ x, outputs M (k x) = p x) :
    outputs M (Tree.bind t k) = {y | ∃ x ∈ u, y ∈ p x} := by
  rw [outputs_bind, h]
  simp only [next]

private theorem project_iter {f : W × Y → Tree (Reply M) (Z ⊕ Y)} {p : X × Y → Set (Z ⊕ Y)}
    {w : W} {x : X} (h : ∀ y, outputs M (f (w, y)) = p (x, y)) (y : Y) :
    outputs M ((Tree.contMonad (Reply M)).iter f (w, y)) = Rel.iter p (x, y) := by
  rw [iter_eq, outputs_dagger, funext h]
  ext z
  change Reach (fun a => p (x, a)) y z ↔ Rel.Run p x y z
  constructor
  · intro path
    induction path with
    | done h => exact .done h
    | step h _ ih => exact .step h ih
  · intro path
    induction path with
    | done h => exact .done h
    | step h _ ih => exact .step h ih

variable {ε : SSA.Eff} {Γ : SSA.Ctx (sig D)} {A : (sig D).Ty}

private theorem var_eq (v : SSA.Var Γ A) (x : (interpretation M).ctx Γ) :
    (free M).interp.var v (treeCtx M Γ x) = (interpretation M).var v x := by
  induction v with
  | z => rfl
  | s v ih => exact ih x.1

theorem project_interp (t : SSA.Tm (sig D) ε Γ A) (x : (interpretation M).ctx Γ) :
    outputs M ((free M).interp.interp t (treeCtx M Γ x)) = (interpretation M).interp t x := by
  induction t with
  | var v =>
    exact (outputs_ret M _).trans (congrArg (fun y => ({y} : Set _)) (var_eq M v x))
  | unit => exact outputs_ret M _
  | pop p v ih => exact project_bind M (ih x) (fun y => outputs_ret M ((free M).op p y))
  | eop f v ih => exact project_bind M (ih x) (fun y => outputs_op M ⟨f, y⟩)
  | let_ a b ha hb => exact project_bind M (ha x) (fun y => hb (x, y))
  | pair a b ha hb =>
    exact project_bind M (ha x) (fun y => project_bind M (hb x) (fun z => outputs_ret M (y, z)))
  | letpair a b ha hb => exact project_bind M (ha x) (fun y => hb ((x, y.1), y.2))
  | inl v h => exact project_bind M (h x) (fun y => outputs_ret M (Sum.inl y))
  | inr v h => exact project_bind M (h x) (fun y => outputs_ret M (Sum.inr y))
  | case v l r h hl hr =>
    refine project_bind M (h x) ?_
    rintro (a | b)
    · exact hl (x, a)
    · exact hr (x, b)
  | abort v h => exact project_bind M (h x) (fun z => z.elim)
  | iter a b ha hb =>
    refine project_bind M (ha x) ?_
    exact project_iter M (fun y => hb (x, y))

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
