module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Range.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25

theorem subst_commutes {V P : Type} (x y : String) (a b : Result V P)
    (distinct : x ≠ y) (e : Expr V P) :
    (e.subst x a).subst y b = (e.subst y b).subst x a := by
  cases e
  case var name =>
    by_cases hx : name = x <;> by_cases hy : name = y <;>
      cases a <;> cases b <;> simp_all [Expr.subst, Result.toExpr]
  case letE binder rhs body =>
    have rhsCommutes := subst_commutes x y a b distinct rhs
    have bodyCommutes := subst_commutes x y a b distinct body
    by_cases hx : binder = some x <;> by_cases hy : binder = some y <;>
      simp_all [Expr.subst]
  case caseE e branches =>
    simp only [Expr.subst, Expr.caseE.injEq, List.map_map, Function.comp_def]
    refine ⟨subst_commutes x y a b distinct e, List.map_congr_left ?_⟩
    intro branch mem
    have smaller := List.sizeOf_lt_of_mem mem
    exact subst_commutes x y a b distinct branch
  all_goals
    simp only [Expr.subst] <;> congr 1 <;> exact subst_commutes x y a b distinct _
termination_by sizeOf e

private theorem result_stuck {other : StepRelation} {e e' : Expr} {s s' : AddressedState}
    (step : Step other e s e' s') : e.toResult = none := by
  cases step <;> try rfl
  cases e <;> simp_all [Expr.otherHead, Expr.toResult]

private theorem copy_inv {other : StepRelation} {p : Place} {e : Expr} {s s' : AddressedState}
    (step : Step other (.copy (.place p)) s e s') :
    ∃ v, s.copy p = some (v, s') ∧ e = .val v := by
  cases step with
  | copy copy => exact ⟨_, copy, rfl⟩
  | copyOperand step => cases result_stuck step
  | other head _ => exact False.elim head

private theorem read_let_inv {other : StepRelation} {x : String} {p : Place} {body e : Expr}
    {s s' : AddressedState} (step : Step other (.letE (some x) (.copy (.place p)) body) s e s') :
    ∃ v, s.copy p = some (v, s') ∧ e = .letE (some x) (.val v) body := by
  cases step with
  | bind result => cases result
  | letRhs step =>
    obtain ⟨v, copy, rfl⟩ := copy_inv step
    exact ⟨v, copy, rfl⟩
  | other head _ => exact False.elim head

private theorem bind_let_inv {other : StepRelation} {x : String} {v : Value} {body e : Expr}
    {s s' : AddressedState} (step : Step other (.letE (some x) (.val v) body) s e s') :
    s' = s ∧ e = body.subst x (.val v) := by
  cases step with
  | bind result =>
    cases result
    exact ⟨rfl, rfl⟩
  | letRhs step => cases result_stuck step
  | other head _ => exact False.elim head

private theorem read_prefix_steps_iff (other : StepRelation) (x : String) (p : Place)
    (body last : Expr) (s final : AddressedState) (n : Nat) :
    Steps (Step other) (n + 2) (.letE (some x) (.copy (.place p)) body) s last final ↔
      ∃ v next, s.copy p = some (v, next) ∧
        Steps (Step other) n (body.subst x (.val v)) next last final := by
  constructor
  · intro steps
    cases steps with
    | succ read rest =>
      obtain ⟨v, copy, rfl⟩ := read_let_inv read
      cases rest with
      | succ bind rest =>
        obtain ⟨rfl, rfl⟩ := bind_let_inv bind
        exact ⟨v, _, copy, rest⟩
  · rintro ⟨v, next, copy, rest⟩
    exact .succ (.letRhs (.copy copy)) (.succ (.bind rfl) rest)

private theorem read_prefix_noTermination (other : StepRelation) (x : String) (p : Place)
    (body : Expr) (s : AddressedState) (n : Nat)
    (rest : ∀ v next, s.copy p = some (v, next) →
      NoTerminationWithin (Step other) (body.subst x (.val v)) next n) :
    NoTerminationWithin (Step other) (.letE (some x) (.copy (.place p)) body) s (n + 2) := by
  apply NoTerminationWithin.succ rfl
  intro _ _ read
  obtain ⟨v, copy, rfl⟩ := read_let_inv read
  apply NoTerminationWithin.succ rfl
  intro _ _ bind
  obtain ⟨rfl, rfl⟩ := bind_let_inv bind
  exact rest v _ copy

private theorem steps_zero_iff (step : StepRelation) (e last : Expr) (s final : AddressedState) :
    Steps step 0 e s last final ↔ e = last ∧ s = final := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .zero

theorem adjacentReads_four_steps_iff (other : StepRelation) (x y : String) (a b : Place)
    (body last : Expr) (s final : AddressedState) (distinct : x ≠ y) :
    Steps (Step other) 4 (adjacentReads x y a b body) s last final ↔
      ∃ va next vb, s.copy a = some (va, next) ∧ next.copy b = some (vb, final) ∧
        (body.subst x (.val va)).subst y (.val vb) = last := by
  have notShadow : (some y : Option String) ≠ some x := by simpa using Ne.symm distinct
  unfold adjacentReads
  rw [show 4 = 2 + 2 by rfl, read_prefix_steps_iff]
  have second (va : Value) (next : AddressedState) :
      Steps (Step other) 2 (.letE (some y) (.copy (.place b)) (body.subst x (.val va)))
          next last final ↔
        ∃ v s', next.copy b = some (v, s') ∧
          Steps (Step other) 0 ((body.subst x (.val va)).subst y (.val v)) s' last final :=
    read_prefix_steps_iff other y b _ last next final 0
  simp only [Expr.subst, ite_eq_right notShadow, second, steps_zero_iff]
  constructor
  · rintro ⟨va, next, readA, vb, _, readB, eq, rfl⟩
    exact ⟨va, next, vb, readA, readB, eq⟩
  · rintro ⟨va, next, vb, readA, readB, eq⟩
    exact ⟨va, next, readA, vb, final, readB, eq, rfl⟩

theorem adjacentReads_can_finish_iff (other : StepRelation) (x y : String) (a b : Place)
    (body : Expr) (s : AddressedState) (distinct : x ≠ y) (wf : s.ReadWellFormed) :
    (∃ last final, Steps (Step other) 4 (adjacentReads x y a b body) s last final) ↔
      s.copy a ≠ none ∧ s.copy b ≠ none := by
  constructor
  · rintro ⟨last, final, trace⟩
    obtain ⟨va, next, vb, readA, readB, _⟩ :=
      (adjacentReads_four_steps_iff other x y a b body last s final distinct).mp trace
    have stable := AddressedState.copy_failure_iff s a b va next wf.2 readA
    exact ⟨by simp [readA], fun fail => by simpa [readB] using stable.mpr fail⟩
  · rintro ⟨goodA, goodB⟩
    obtain ⟨⟨va, next⟩, readA⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr goodA)
    have stable := AddressedState.copy_failure_iff s a b va next wf.2 readA
    have goodNext := fun fail => goodB (stable.mp fail)
    obtain ⟨⟨vb, final⟩, readB⟩ :=
      Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr goodNext)
    let last := (body.subst x (.val va)).subst y (.val vb)
    refine ⟨last, final, (adjacentReads_four_steps_iff other x y a b body last s final distinct).mpr ?_⟩
    exact ⟨va, next, vb, readA, readB, rfl⟩

private theorem adjacentReads_noTermination (other : StepRelation) (x y : String) (a b : Place)
    (body : Expr) (s : AddressedState) (distinct : x ≠ y) :
    NoTerminationWithin (Step other) (adjacentReads x y a b body) s 4 := by
  have notShadow : (some y : Option String) ≠ some x := by simpa using Ne.symm distinct
  unfold adjacentReads
  apply read_prefix_noTermination (n := 2)
  intro v next _
  simp only [Expr.subst, ite_eq_right notShadow]
  apply read_prefix_noTermination (n := 0)
  exact fun _ _ _ => .zero

private theorem adjacentReads_same_states (other : StepRelation) (x y : String) (a b : Place)
    (body : Expr) (s : AddressedState) (distinct : x ≠ y) :
    IdenticalStatesAfter (Step other) (adjacentReads x y a b body)
      (adjacentReads y x b a body) s 4 := by
  intro last final trace
  obtain ⟨va, next, vb, readA, readB, eq⟩ :=
    (adjacentReads_four_steps_iff other x y a b body last s final distinct).mp trace
  apply (adjacentReads_four_steps_iff other y x b a body last s final (Ne.symm distinct)).mpr
  have swapped : (do
      let (vb, next) ← s.copy b
      let (va, last) ← next.copy a
      pure (va, vb, last) : Option (Value × Value × AddressedState)) = some (va, vb, final) := by
    rw [← AddressedState.copy_commutes s a b]
    simp [readA, readB]
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at swapped
  obtain ⟨⟨vb', next'⟩, readB', ⟨va', final'⟩, readA', matchResult⟩ := swapped
  cases matchResult
  exact ⟨_, next', _, readB', readA', (subst_commutes x y (.val _) (.val _) distinct body).symm.trans eq⟩

theorem read_reorder_four (other : StepRelation) (x y : String) (a b : Place) (body : Expr)
    (distinct : x ≠ y) :
    EventuallyEqualAt (Step other) (adjacentReads x y a b body) (adjacentReads y x b a body) 4 := by
  intro s _
  exact ⟨adjacentReads_noTermination other x y a b body s distinct,
    adjacentReads_noTermination other y x b a body s (Ne.symm distinct),
    adjacentReads_same_states other x y a b body s distinct,
    adjacentReads_same_states other y x b a body s (Ne.symm distinct)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25
