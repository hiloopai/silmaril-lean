module

import Silmaril.Logic.Smt.Euf.Thms
import all Silmaril.Logic.Smt.Euf.Finite.Thms
meta import Silmaril.Logic.Smt.Euf.Finite.Thms
import Silmaril.Logic.Smt.DPLLT.Euf.Thms

namespace Silmaril.Logic.Smt.Euf.Tests

private abbrev sig : Uflia.Signature Unit := ⟨fun _ _ _ => Fin 6⟩

-- Here symbol IDs are uniform across profiles. Egg replay compares the
-- arities and sort profiles independently before calling this matcher.
private def matchOp : OpMatch sig := fun a b =>
  if h : (a : Fin 6) = b then some ⟨heq_of_eq h⟩ else none

private theorem matchOp_self : Finite.MatchesSelf matchOp := fun op => by
  simp [matchOp]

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

private def resultIndex {p : Problem sig} : Finite.Result p → Option Nat
  | .conflict i _ => some i.val
  | .sat _ => none

-- The first disequality remains open. Symmetry, transitivity and two levels of
-- ordered congruence are needed to close the second.
example : resultIndex (Finite.solve matchOp matchOp_self problem problem_user) = some 1 := by
  decide +kernel

#guard resultIndex (Finite.solve matchOp matchOp_self problem problem_user) == some 1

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

private def learned : Option (PLift (DPLLT.ValidClause atomMap trail.blockingClause)) :=
  match Finite.solve matchOp matchOp_self problem problem_user with
  | .conflict i derived =>
    some ⟨DPLLT.valid_blockingClause_of_euf_collapsed trail lookup
      (fun l _ => Array.getElem_map _ l.atom.isLt) (Finite.conflict_collapsed i derived)⟩
  | .sat _ => none

example : learned.isSome = true := by decide +kernel

private abbrev satisfiable : Problem sig := ⟨problem.equalities, [⟨sort, a, d⟩]⟩

private theorem satisfiable_user : satisfiable.UsesUserSorts := by
  intro e he
  apply problem_user e
  simp only [List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he ⊢
  exact he.imp_right (Or.imp_right Or.inl)

private def separatingModel : Uflia.Model sig where
  carriers := ⟨fun _ => Bool, fun _ => ⟨false⟩⟩
  operation {_ _ output} op _ := match output with
    | .bool => false
    | .int => 0
    | .user _ => op == 3

example : satisfiable.toSmt.Sat := by
  apply (Problem.sat_iff_not_collapsed satisfiable_user).mpr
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

private def satResult := Finite.solve matchOp matchOp_self satisfiable satisfiable_user

example : resultIndex satResult = none := by decide +kernel

example : satisfiable.toSmt.Sat := by
  have hg : resultIndex satResult = none := by decide +kernel
  cases h : satResult with
  | sat model => exact model
  | conflict i _ => simp [h, resultIndex] at hg

-- A permutation of distinct arguments does not make two applications congruent.
private abbrev ordered : Problem sig := ⟨[], [⟨sort, f a d, f d a⟩]⟩

private theorem ordered_user : ordered.UsesUserSorts := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  simp [Atom.UsesUserSorts, Term.UsesUserSorts, a, d, constant, f, Fin.forall_fin_succ]

example : resultIndex (Finite.solve matchOp matchOp_self ordered ordered_user) = none := by
  decide +kernel

-- One symbol ID can occur at distinct profiles. The enclosing result sort
-- agrees, but the two ordered input profiles differ.
private abbrev twoSortSig : Uflia.Signature Bool := ⟨fun _ _ _ => Unit⟩
private def matchUnit : OpMatch twoSortSig := fun _ _ => some ⟨HEq.rfl⟩

private def profiled (name : Bool) : Term twoSortSig (.user false) :=
  .app () (n := 1) (w := fun _ => Uflia.SortCode.user name) fun _ =>
    .app () (n := 0) (w := Fin.elim0) (fun i => i.elim0)

private abbrev profiles : Problem twoSortSig :=
  ⟨[], [⟨.user false, profiled false, profiled true⟩]⟩

private theorem profiles_user : profiles.UsesUserSorts := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  simp [Atom.UsesUserSorts, Term.UsesUserSorts, profiled]

example : (match Finite.solve matchUnit (fun _ => rfl) profiles profiles_user with
    | .sat _ => true
    | .conflict .. => false) = true := by decide +kernel

-- A named user sort with no ground terms still has an inhabited carrier in the model.
private abbrev emptySig : Uflia.Signature Unit := ⟨fun _ _ _ => Empty⟩
private abbrev emptyProblem : Problem emptySig := ⟨[], []⟩

example : ∃ M : Uflia.Model emptySig, emptyProblem.toSmt.Holds M ∧ Nonempty (M.carriers.user ()) := by
  obtain ⟨M, hM⟩ := (Problem.sat_iff_not_collapsed (p := emptyProblem) (fun _ h => nomatch h)).mpr
    (fun ⟨_, h, _⟩ => nomatch h)
  exact ⟨M, hM, M.carriers.nonempty ()⟩

private def emptyOp : OpMatch emptySig := fun a _ => nomatch a

example : (match Finite.solve emptyOp (fun a => nomatch a) emptyProblem
    (fun _ h => nomatch h) with
    | .sat _ => true
    | .conflict .. => false) = true := by decide +kernel

-- A user-sorted result cannot hide a Boolean argument inside the pure fragment.
private def boolConstant : Term sig .bool :=
  .app (0 : Fin 6) (n := 0) (w := Fin.elim0) (fun i => i.elim0)
private def mixed : Ground :=
  .app (4 : Fin 6) (n := 1) (w := fun _ => Uflia.SortCode.bool) (fun _ => boolConstant)

private def intConstant : Term sig .int :=
  .app (0 : Fin 6) (n := 0) (w := Fin.elim0) (fun i => i.elim0)

private def mixedInt : Ground :=
  .app (4 : Fin 6) (n := 1) (w := fun _ => Uflia.SortCode.int) (fun _ => intConstant)

example : ¬ Term.UsesUserSorts mixedInt := by
  intro h
  obtain ⟨u, hu⟩ := (h.2 0).1
  cases hu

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

/-- info: 'Silmaril.Logic.Smt.Euf.Finite.mem_table_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.Finite.mem_table_iff

/-- info: 'Silmaril.Logic.Smt.Euf.Finite.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.Finite.solve

/-- info: 'Silmaril.Logic.Smt.Euf.Finite.table_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.Finite.table_fixed

/-- info: 'Silmaril.Logic.Smt.Euf.Finite.conflict_collapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Euf.Finite.conflict_collapsed
