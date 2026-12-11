module

import Silmaril.Logic.Lem.Reconstruction.Shape.Thms

/-! # Passing a grouped operand through a polymorphic call, a let and a conditional -/

namespace Silmaril.Logic.Lem.Reconstruction.Shape.Tests
open Core Elaboration
open Expression (Tree)
open Elaboration.Shape (Locals sourceScheme)

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def idExpr (x : String) : Surface.Expr := ⟨default, .ident (path x)⟩
private def keep := ["Shapes", "keep"]
private def ns := Namespace.mk [] [("keep", keep)] []
private abbrev sig : Core.Scheme := ⟨1, .arr (.param 0) (.param 0)⟩
private def w := World.initial.extend keep sig (.lam (.var 0))
private def ref (a : Ty 0) : Ref w.frag 0 := ⟨sig, .inr .fresh, fun _ => a⟩
private def rhs : Surface.Expr := ⟨default, .app (idExpr "keep") (idExpr "y")⟩
private def bind : Surface.Binding Surface.Expr := ⟨.value ⟨default, .app (path "x") []⟩, none, rhs⟩
private def branch : Surface.Expr := ⟨default, .ite ⟨default, .lit (.bool true)⟩ (idExpr "x") (idExpr "y")⟩

variable {a : Ty 0} (u v : TupleShape.Key a)
private abbrev Γ (a : Ty 0) : Ctx 0 2 := fun _ => a
private def slots : Locals (Γ a) := Fin.cases (some u) (fun _ => some v)

private def fn (a : Ty 0) :
    Tree w.lookup ns [] (Expression.ordinary []) ["x", "y"] (Γ a) (idExpr "keep").val (.arr a a) :=
  .global (get := w.lookup) (ps := []) (ls := ["x", "y"]) (Γ := Γ a) (p := path "keep") (k := keep)
    (ref a) rfl (.value rfl) rfl

private def use (a : Ty 0) :
    Tree w.lookup ns [] (Expression.ordinary []) ["x", "y"] (Γ a) (.letIn bind branch) a :=
  .letIn (ps := []) (a := a) (x := (path "x").root) (rhs := rhs) rfl
    (.app (fn a) (.var (ls := ["x", "y"]) (i := 1) rfl rfl))
    (.ite .bool (.var (ls := ["x", "x", "y"]) (i := 0) rfl rfl) (.var (ls := ["x", "x", "y"]) (i := 2) rfl rfl))

private theorem identity (x : TupleShape.Key a) :
    Tracks (sourceScheme w ns) ordinary (fn a) (slots u v) (arrow x x) :=
  ⟨TupleShape.ofClear sig.body rfl, rfl, fun _ => x, rfl⟩

private theorem forced : Rigid (use a) :=
  ⟨.inr ⟨⟨rfl, _, _, rfl, fun i => List.mem_singleton.mpr (Fin.val_eq_zero i)⟩, trivial⟩, .inl trivial⟩

private theorem body : Tracks (sourceScheme w ns) ordinary (use a) (slots u v) v :=
  ⟨v, ⟨v, identity u v v, rfl⟩, rfl, rfl, rfl⟩

-- The two locals have equal carriers. The earlier x does not determine
-- the result, even though the Core type of the let binder is unchanged.
example (k : TupleShape.Key a) : Tracks (sourceScheme w ns) ordinary (use a) (slots u v) k ↔ k = v :=
  ⟨fun h => h.unique (body u v) forced, fun eq => eq.symm ▸ body u v⟩

example : Elaboration.Shape.Of w ns [] ["x", "y"] (Γ a) (slots u v) (.letIn bind branch) v :=
  (body u v).grouping ⟨rfl, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩

-- Without the application, both refinements of the same reference
-- and Core substitution are legal. A bare empty list is similar.
example : Tracks (sourceScheme w ns) ordinary (fn a) (slots u v) (arrow u u) ∧
    Tracks (sourceScheme w ns) ordinary (fn a) (slots u v) (arrow v v) :=
  ⟨identity u v u, identity u v v⟩

example : Typed (Expression.registered w.lookup) (sourceScheme w ns) ns [] ordinary ["x", "y"] (Γ a)
    (slots u v) (.list []) (list u) := .nil

end Silmaril.Logic.Lem.Reconstruction.Shape.Tests
