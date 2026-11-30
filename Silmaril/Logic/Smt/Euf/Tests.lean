module

import Silmaril.Logic.Smt.Euf.Thms

namespace Silmaril.Logic.Smt.Euf.Tests

private abbrev sig : Uflia.Signature Unit := ⟨fun _ _ _ => Fin 6⟩

-- Here symbol IDs are uniform across profiles. Egg replay compares the
-- arities and sort profiles independently before calling this matcher.
private def matchOp : OpMatch sig := fun a b =>
  if h : (a : Fin 6) = b then some ⟨heq_of_eq h⟩ else none

private abbrev sort : Uflia.SortCode Unit := .user ()
private abbrev Ground := Term sig sort

private def constant (id : Fin 6) : Ground := .app id (n := 0) (w := Fin.elim0) (fun i => i.elim0)
private def g (t : Ground) : Ground := .app (4 : Fin 6) (n := 1) (w := fun _ => sort) (fun _ => t)
private def f (t u : Ground) : Ground :=
  .app (5 : Fin 6) (n := 2) (w := fun _ => sort) (Fin.cases t (fun _ => u))

private def a := constant 0
private def b := constant 1
private def c := constant 2
private def d := constant 3

private abbrev problem : Problem sig :=
  ⟨[⟨sort, a, b⟩, ⟨sort, c, b⟩], [⟨sort, a, d⟩, ⟨sort, f a (g c), f c (g a)⟩]⟩

private def ac : Receipt problem.equalities sort :=
  .trans (Receipt.assume (equalities := problem.equalities) 0)
    (.symm (Receipt.assume (equalities := problem.equalities) 1))

private def nested {premises : List (Atom sig)} (lr : Receipt premises sort) : Receipt premises sort :=
  .congr (5 : Fin 6) (n := 2) (w := fun _ => sort) (Fin.cases lr fun _ =>
    .congr (4 : Fin 6) (n := 1) (w := fun _ => sort) (fun _ => .symm lr))

private def conflict : Conflict problem := ⟨1, nested ac⟩

example : problem.toSmt.Unsat := checkConflict_sound matchOp (c := conflict) (by decide)

-- The same receipt does not refute another input disequality.
example : checkConflict matchOp (⟨0, nested ac⟩ : Conflict problem) = false := by decide

-- Even with all premises present, the two available arrows do not join as written.
example : (checkEquality matchOp (equalities := problem.equalities) ⟨sort, a, c⟩
    (.trans (Receipt.assume (equalities := problem.equalities) 0)
      (Receipt.assume (equalities := problem.equalities) 1))).isSome = false := by decide

-- With c = b removed, the offered congruence derives
-- f(a, g(b)) = f(b, g(a)). It cannot close the original disequality.
private abbrev missingPremise : Problem sig :=
  { problem with equalities := [⟨sort, a, b⟩] }

private def insufficient : Conflict missingPremise :=
  ⟨1, nested (Receipt.assume (equalities := missingPremise.equalities) 0)⟩

example : checkConflict matchOp insufficient = false := by decide

end Silmaril.Logic.Smt.Euf.Tests
