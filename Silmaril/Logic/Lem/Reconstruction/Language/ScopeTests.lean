module

import Silmaril.Logic.Lem.Reconstruction.Language.Scopes
import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Thms

/-! # A shadowed list input and a nullary constructor -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests
open Core Expression Extras
open Pattern.Linker (scope)
open Pattern.Source (atScope)

private abbrev ns := Elaboration.Namespace.mk [] [] []
private abbrev name : Surface.Name := ⟨default, "x"⟩
private abbrev x : Surface.Expr := ⟨default, .ident ⟨name, []⟩⟩
private abbrev p : Surface.Pattern := ⟨default, .app ⟨name, []⟩ []⟩
private abbrev l : Pattern.Locals 0 := [("x", .list .bool)]
private abbrev outer : Demand := ⟨[], ["x"], (scope l).val, .list .bool, [], false⟩
private abbrev inner : Pattern.Locals 0 := ("x", .bool) :: l

/-- In `[x | forall (x MEM x) | x]`, only the domain refers to the outer list. -/
private abbrev src := Surface.ExprNode.comprehension true x [.list p x] x
private abbrev qs : Fin 3 → Site [] :=
  Fin.cons (atScope l x (.list .bool)) (pairSites inner .bool x x)

private def range : Ranges {} ns [] [] l [] [.list p x] (.collect .bool x x) qs :=
  .list (Patterns.Binds.name (.inl (by simp))) (by simp) .collect

private def input : Tree (Store.lookup {}) ns [] (outer.forms {} ns) ["x"] (scope l).val x.val (.list .bool) :=
  .var (i := 0) rfl rfl

private def output : Tree (Store.lookup {}) ns [] (outer.forms {} ns) ["x", "x"] (scope inner).val x.val .bool :=
  .var (i := 0) rfl rfl

private def tree : outer.Tree {} ns src :=
  .form (.inr (.inl (.inr (.inr (.collect (scope l).property (by decide) range)))))
    (Fin.cases input (Fin.cases output (fun _ => output)))

example : outer.Judges {} ns src := Demand.judges_iff.mpr
  ⟨tree, Fin.cases trivial (Fin.cases trivial (fun _ => trivial))⟩

example {D : TypeModel} (I : Language.Inputs D) (M : Valuation D {}) :
    Demand.denote tree I M Fin.elim0 (Env.push (fun i => i.elim0) [true, false, true]) = [true, true] := by
  rfl

private abbrev key := ["Demo", "X"]
private abbrev visible : Elaboration.Namespace := .table ["Demo"] [("X", key)] [] {constructors := [key]}
private abbrev token : Ty 0 := Library.Scalar.atom ["Demo"] "token"
private abbrev store : Store := {values := [(key, ⟨0, token⟩)]}
private abbrev tag : Surface.Name := ⟨default, "X"⟩
private abbrev pat : Surface.Pattern := ⟨default, .app ⟨tag, []⟩ []⟩
private abbrev body : Surface.Expr := ⟨default, .ident ⟨tag, []⟩⟩
private abbrev demand : Demand := ⟨[], [], Fin.elim0, .arr .bool .bool, [], false⟩

/-- Ordinary expression syntax alone permits a spurious Boolean identity. -/
private def capture : demand.Tree store visible (.lambda [pat] body) :=
  .lam (x := "X") (by decide) ⟨tag, none, rfl, rfl, by simp⟩ (.var (i := 0) rfl rfl)

example : demand.Typed store visible (.lambda [pat] body) := Demand.typed_iff.mpr ⟨capture⟩

/-- The guard rejects that reading even in the presence of extra rules. -/
example : ¬ Scoped capture := fun h =>
  Variable.nullary (g := store) (ns := visible) (ls := []) (x := "X") (k := key)
    (by simp) rfl (show store.known key ⟨0, token⟩ from rfl) h.1

end Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests
