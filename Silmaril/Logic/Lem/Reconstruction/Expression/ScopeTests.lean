module

import Silmaril.Logic.Lem.Reconstruction.Expression.Weakening

/-! # Inserting a local before a free variable and beneath a shadowing binder -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.ScopeTests
open Core Elaboration Indreln.Binders

private def path (s : String) : Surface.Path := ⟨⟨default, s⟩, []⟩
private def name (s : String) : Surface.Expr := ⟨default, .ident (path s)⟩
private def pat : Surface.Pattern := ⟨default, .app (path "x") []⟩
private def src : Surface.ExprNode := .lambda [pat] ⟨default, .tuple [name "x", name "y"]⟩
private def ns := Namespace.mk [] [] []
private abbrev Γ : Ctx 0 1 := fun _ => .bool
private abbrev result : Ty 0 := .arr .bool (.prod .bool .bool)

private def body : Tree World.initial.lookup ns [] (ordinary []) ["y"] Γ src result :=
  .lam (x := "x") (by decide) ⟨_, none, rfl, rfl, by simp⟩
    (.pair (.var (ls := ["x","y"]) (i := 0) rfl rfl) (.var (ls := ["x","y"]) (i := 1) rfl rfl))

private theorem fresh : body.UsesOnly (· ≠ "x") := ⟨.inl rfl, .inr (by decide)⟩
private def moved := body.weaken "x" .nat fresh

-- The nearest x is still the Boolean binder. The free y is now at index two.
example : moved.emit noForms = rename (Move.insert ["y"] Γ "x" .nat).ren (body.emit noForms) :=
  body.weaken_emit "x" .nat fresh noForms

local instance : TypeModel := .unit

example (v : Nat) (x y : Bool) :
    moved.denote World.initial.model Fin.elim0 noForms (Env.push (fun _ => y) v) x = (x, y) :=
  congrFun (body.denote_weaken "x" .nat fresh World.initial.model Fin.elim0 noForms (fun _ => y) v) x

-- Inserting a new y instead would capture the reference to the old y.
example : ¬ body.UsesOnly (· ≠ "y") := fun h => h.2.elim (by decide) (· rfl)
example : ¬ (Move.insert ["y"] Γ "y" .bool).keepsName "y" := Move.insert_capture _ _
example : ¬ (Move.insert ["y"] Γ "Dep" .bool).keepsName "Dep" := Move.insert_capture _ _

end Silmaril.Logic.Lem.Reconstruction.Expression.ScopeTests
