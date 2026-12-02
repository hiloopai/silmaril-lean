module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
import all Silmaril.Logic.Milawa.Level8.EqTrace.Defs

public section

namespace Silmaril.Milawa.Level8.EqTrace.Proofs

private theorem object_compare_swap (a b : Object) :
    (objectCompare a b).swap = objectCompare b a := by
  induction a generalizing b with
  | nat n =>
    cases b with
    | nat m => exact Nat.compare_swap n m
    | symbol _ => rfl
    | cons _ _ => rfl
  | symbol sym =>
    cases b with
    | symbol other => exact (Std.OrientedOrd.eq_swap (a := other) (b := sym)).symm
    | nat _ => rfl
    | cons _ _ => rfl
  | cons head tail ihHead ihTail =>
    cases b with
    | cons otherHead otherTail =>
      simp only [objectCompare, Ordering.swap_then, ihHead, ihTail]
    | nat _ => rfl
    | symbol _ => rfl

private theorem term_compare_swap (a b : Term) : (termCompare a b).swap = termCompare b a := by
  obtain ⟨av, af, ac⟩ := termCounts a
  obtain ⟨bv, bf, bc⟩ := termCounts b
  simp [termCompare, Ordering.swap_then, Nat.compare_swap, object_compare_swap]

theorem term_less_asymm {a b : Term} (order : termLess a b = true) :
    termLess b a = false := by
  have h : termCompare a b = .lt := beq_iff_eq.mp order
  simp [termLess, ← term_compare_swap a b, h, Ordering.swap]

theorem ordered_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) : termLess tree.ends.lhs tree.ends.rhs = true := by
  cases tree with
  | node method ends children =>
    simp only [sourceGuard, Tree.guard, Endpoints.guard, Bool.and_eq_true] at guard
    exact guard.2.1.1.2

private theorem negativeBinary_term {left right : NegativeEncoding} {a b : Term}
    {encoded : NegativeEncoding × Term}
    (h : negativeBinary left right a b = some encoded) :
    (a = nilTerm ∧ encoded = (left, b)) ∨ (b = nilTerm ∧ encoded = (right, a)) := by
  unfold negativeBinary at h
  split at h
  · exact Or.inl ⟨beq_iff_eq.mp ‹_›, (Option.some.inj h).symm⟩
  · split at h
    · exact Or.inr ⟨beq_iff_eq.mp ‹_›, (Option.some.inj h).symm⟩
    · contradiction

theorem negative_term {term : Term} {encoded : NegativeEncoding × Term}
    (h : negative? term = some encoded) : encoded.1.term encoded.2 = term := by
  unfold negative? at h
  split at h
  next guts =>
    obtain rfl := Option.some.inj h
    rfl
  next guts yes no =>
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp ‹_› |>.imp beq_iff_eq.mp beq_iff_eq.mp
      rfl
    · contradiction
  next a b =>
    rcases negativeBinary_term h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  next a b =>
    rcases negativeBinary_term h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  next => contradiction

private theorem direct_term {mode : Bool} {term : Term} {leaf : Leaf}
    (h : direct? mode term = some leaf) : leaf.hypothesis = term := by
  unfold direct? at h
  cases he : negative? term with
  | none => simp [he] at h
  | some encoded =>
    obtain ⟨kind, guts⟩ := encoded
    have exactTerm := negative_term he
    simp only [he, bind, Option.bind] at h
    split at h <;> try contradiction
    next name a b =>
      split at h
      · have nameEq : name = relationName mode := beq_iff_eq.mp ‹_›
        subst name
        split at h
        · obtain rfl := Option.some.inj h
          exact exactTerm
        · split at h
          · obtain rfl := Option.some.inj h
            exact exactTerm
          · contradiction
      · contradiction

private theorem leaf_term {method : Method} {term : Term} {leaf : Leaf}
    (h : leafFor method term = some leaf) : leaf.hypothesis = term := by
  cases method
  case primary => exact direct_term h
  case directIff => exact direct_term h
  case secondary =>
    simp only [leafFor] at h
    split at h
    · contradiction
    · obtain rfl := Option.some.inj h
      rfl
  case negativeIff =>
    simp only [leafFor] at h
    cases he : negative? term with
    | none => simp [he] at h
    | some encoded =>
      obtain ⟨kind, guts⟩ := encoded
      have exactTerm := negative_term he
      simp only [he, bind, Option.bind] at h
      split at h
      · contradiction
      · obtain rfl := Option.some.inj h
        exact exactTerm
  all_goals contradiction

private theorem selection_spec {method : Method} {ends : Endpoints}
    {terms : List Term} {selected : Selection}
    (h : select method ends terms = some selected) :
    selected.terms = terms ∧ selected.leaf.ends = ends := by
  induction terms generalizing selected with
  | nil => contradiction
  | cons head tail ih =>
    simp only [select] at h
    cases hm : (leafFor method head).filter (fun leaf => leaf.ends == ends) with
    | some leaf =>
      rw [hm, Option.some.injEq] at h
      subst selected
      simp only [Option.filter_eq_some_iff, beq_iff_eq] at hm
      exact ⟨congrArg (· :: tail) (leaf_term hm.1), hm.2⟩
    | none =>
      rw [hm] at h
      obtain ⟨next, hnext, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ht, he⟩ := ih hnext
      exact ⟨congrArg (head :: ·) ht, he⟩

theorem ordered_hypothesis_spec {method : Method} {ends : Endpoints}
    {box : Hypbox} {choice : OrderedHypothesis}
    (h : selectHypothesis method ends box = some choice) :
    choice.box = box ∧ choice.leaf.ends = ends := by
  cases box with
  | mk left right =>
    simp only [selectHypothesis] at h
    cases hs : select method ends left with
    | some selected =>
      rw [hs, Option.some.injEq] at h
      subst choice
      obtain ⟨ht, he⟩ := selection_spec hs
      exact ⟨congrArg (⟨·, right⟩ : List Term → Hypbox) ht, he⟩
    | none =>
      rw [hs] at h
      obtain ⟨selected, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ht, he⟩ := selection_spec hs
      exact ⟨congrArg (⟨left, ·⟩ : List Term → Hypbox) ht, he⟩

private theorem clause_prepend (head : Term) (tail : List Term) :
    clause (head :: tail) =
      some (match clause tail with
        | none => literal head
        | some rest => .por (literal head) rest) := by
  cases tail <;> rfl

private theorem selection_clause (selected : Selection) :
    clause selected.terms = some selected.disjunction := by
  induction selected with
  | here => rfl
  | there head next ih =>
    change clause (head :: next.terms) = _
    rw [clause_prepend, ih]
    rfl

theorem ordered_hypothesis_formula (choice : OrderedHypothesis) :
    choice.box.formula = some choice.common := by
  cases choice <;> rename_i other₁ other₂
  · cases other₂ <;> simp only [OrderedHypothesis.box, Hypbox.formula,
      OrderedHypothesis.common, selection_clause] <;> rfl
  · cases other₁ <;> simp only [OrderedHypothesis.box, Hypbox.formula,
      OrderedHypothesis.common, selection_clause] <;> rfl

theorem transitivity_guard_spec {method : Transitivity} {ends first second : Endpoints}
    (h : method.guard ends first second = true) :
    let chain := method.chain first second
    ends.lhs = chain.1.lhs ∧ chain.1.rhs = chain.2.lhs ∧ ends.rhs = chain.2.rhs ∧
      (ends.iffp || !first.iffp) = true ∧ (ends.iffp || !second.iffp) = true := by
  unfold Transitivity.guard at h
  generalize method.chain first second = chain at h ⊢
  rcases chain with ⟨ab, bc⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, hm⟩, hr⟩, modes⟩ := h
  rcases Bool.or_eq_true_iff.mp modes with mode | both
  · exact ⟨hl, hm, hr, by simp [mode], by simp [mode]⟩
  · obtain ⟨firstMode, secondMode⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨hl, hm, hr, by simp [firstMode], by simp [secondMode]⟩

end Silmaril.Milawa.Level8.EqTrace.Proofs
