module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Determination
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Grouping

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration
open Expression (Tree noForms)

private def b : Surface.Expr := ⟨default, .lit (.bool true)⟩
private def two : Surface.Expr := ⟨default, .tuple [b, b]⟩
private def three : Surface.Expr := ⟨default, .tuple [b, b, b]⟩
private abbrev pairTy : Ty 0 := .prod .bool .bool
private abbrev tripleTy : Ty 0 := .prod .bool pairTy
private abbrev four : Ty 0 := .prod .bool tripleTy

private def triple : TupleShape.Key tripleTy :=
  ⟨TupleShape.tuple [.bool, .bool, .bool], by decide +kernel, by rw [TupleShape.lower_tuple]; rfl⟩

private def left : TupleShape.Key four :=
  ⟨TupleShape.tuple [.bool, .bool, pairTy], by decide +kernel, by rw [TupleShape.lower_tuple]; rfl⟩

private def right : TupleShape.Key four := pair boolean triple

variable (w : World) (ns : Namespace)

-- The two emitted terms are definitionally equal, even before
-- forgetting Core typing. The arity distinction moves inward.
private def before : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 (.tuple [b, b, two]) four :=
  .tuple .bool (.pair .bool (.pair .bool .bool))

private def after : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 (.tuple [b, three]) four :=
  .pair .bool (.tuple .bool (.pair .bool .bool))

theorem collision :
    ∃ (a : Ty 0) (e f : Surface.ExprNode) (x : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 e a)
      (y : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 f a) (k j : TupleShape.Key a),
      x.emit noForms = y.emit noForms ∧ Rigid x ∧ Rigid y ∧
      Tracks (Elaboration.Shape.sourceScheme w ns) ordinary x (fun i => i.elim0) k ∧
      Tracks (Elaboration.Shape.sourceScheme w ns) ordinary y (fun i => i.elim0) j ∧ k ≠ j := by
  refine ⟨four, _, _, before w ns, after w ns, left, right, rfl,
    ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
  · exact ⟨boolean, pair boolean (pair boolean boolean), ⟨_, rfl, rfl, rfl⟩, rfl,
      _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
  · exact ⟨boolean, triple, rfl, rfl, boolean, pair boolean boolean, ⟨_, rfl, rfl, rfl⟩, rfl,
      _, _, rfl, rfl, rfl⟩
  · intro eq
    cases congrArg Subtype.val eq

theorem typing_loses_shape :
    ∃ (e : Surface.ExprNode) (a : Ty 0),
      Expression.Typed (Expression.registered w.lookup) ns [] (Expression.ordinary []) [] Fin.elim0 e a ∧
      ∀ b (k : TupleShape.Key b), ¬ Typed (Expression.registered w.lookup)
        (Elaboration.Shape.sourceScheme w ns) ns [] ordinary [] Fin.elim0 (fun i => i.elim0) e k := by
  let e := Surface.ExprNode.ite b ⟨default, .tuple [b, b, two]⟩ ⟨default, .tuple [b, three]⟩
  refine ⟨e, four, .ite .bool (before w ns).typing (after w ns).typing, ?_⟩
  intro _ _ h
  have := ite_width h
  contradiction

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
