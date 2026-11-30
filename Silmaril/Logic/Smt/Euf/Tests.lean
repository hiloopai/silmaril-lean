module

import Silmaril.Logic.Smt.Euf.Thms
import Silmaril.Logic.Smt.DPLLT.Euf.Thms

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

private theorem problem_user : problem.UsesUserSorts := by
  intro e he
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [Atom.UsesUserSorts, Term.UsesUserSorts, a, b, c, d, constant, g, f, Fin.forall_fin_succ]

example : problem.Collapsed :=
  (Problem.unsat_iff_collapsed problem_user).mp (checkConflict_sound matchOp (c := conflict) (by decide))

private def table : Array (Atom sig) := (problem.equalities ++ problem.disequalities).toArray
private def atomMap : DPLLT.AtomMap sig := ⟨table.map Atom.toSmt⟩
private def lookup (i : atomMap.Index) : Atom sig :=
  table[i.val]'(by simpa only [atomMap, Array.size_map] using i.isLt)
private def trail : DPLLT.Trail atomMap :=
  [⟨⟨0, by decide +kernel⟩, true⟩, ⟨⟨1, by decide +kernel⟩, true⟩,
   ⟨⟨2, by decide +kernel⟩, false⟩, ⟨⟨3, by decide +kernel⟩, false⟩]

example : DPLLT.ValidClause atomMap trail.blockingClause := by
  apply DPLLT.valid_blockingClause_of_euf_collapsed trail lookup
  · intro l _
    exact Array.getElem_map _ l.atom.isLt
  · change problem.Collapsed
    exact checkConflict_collapsed matchOp (c := conflict) (by decide)

private abbrev satisfiable : Problem sig := ⟨problem.equalities, [⟨sort, a, d⟩]⟩

private def separatingModel : Uflia.Model sig where
  carriers := ⟨fun _ => Bool, fun _ => ⟨false⟩⟩
  operation {_ _ output} op _ := match output with
    | .bool => false
    | .int => 0
    | .user _ => op == 3

example : satisfiable.toSmt.Sat := by
  have pure : satisfiable.UsesUserSorts := by
    intro e he
    apply problem_user e
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he ⊢
    exact he.imp_right (Or.imp_right Or.inl)
  apply (Problem.sat_iff_not_collapsed pure).mpr
  rintro ⟨e, he, closes⟩
  have assumed (a : Atom sig) (ha : a ∈ satisfiable.equalities) :
      separatingModel.Holds (Atom.toSmt a) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact (Atom.holds_iff _ _).mpr rfl
  have same := (Atom.holds_iff _ _).mp (closure_sound closes separatingModel assumed)
  have chosen : e = ⟨sort, a, d⟩ := List.mem_singleton.mp he
  subst e
  change false = true at same
  cases same

-- A named user sort with no ground terms still has an inhabited carrier in the model.
private abbrev emptySig : Uflia.Signature Unit := ⟨fun _ _ _ => Empty⟩
private abbrev emptyProblem : Problem emptySig := ⟨[], []⟩

example : ∃ M : Uflia.Model emptySig, emptyProblem.toSmt.Holds M ∧ Nonempty (M.carriers.user ()) := by
  obtain ⟨M, hM⟩ := (Problem.sat_iff_not_collapsed (p := emptyProblem) (fun _ h => nomatch h)).mpr
    (fun ⟨_, h, _⟩ => nomatch h)
  exact ⟨M, hM, M.carriers.nonempty ()⟩

-- A user-sorted result cannot hide a Boolean argument inside the pure fragment.
private def boolConstant : Term sig .bool :=
  .app (0 : Fin 6) (n := 0) (w := Fin.elim0) (fun i => i.elim0)
private def mixed : Ground :=
  .app (4 : Fin 6) (n := 1) (w := fun _ => Uflia.SortCode.bool) (fun _ => boolConstant)

example : ¬ Term.UsesUserSorts mixed := by
  intro h
  obtain ⟨u, hu⟩ := (h.2 0).1
  cases hu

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

/-- info: 'Silmaril.Logic.Smt.Euf.checkConflict_collapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.checkConflict_collapsed

/-- info: 'Silmaril.Logic.Smt.Euf.exists_model_eval_eq_iff_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.exists_model_eval_eq_iff_closure

/-- info: 'Silmaril.Logic.Smt.Euf.Problem.unsat_iff_collapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.Problem.unsat_iff_collapsed

/-- info: 'Silmaril.Logic.Smt.DPLLT.valid_blockingClause_of_euf_collapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.DPLLT.valid_blockingClause_of_euf_collapsed
