module

public import Silmaril.Logic.HOL4.TypeDefinition

@[expose] public section

/-! # HOL4's singleton type and its choice-defined inhabitant

As in oneScript.sml the predicate is the identity on bool.
Here the representation functions receive private local names. -/

namespace Silmaril.Logic.HOL4.TypeDefinition.Examples

def key : QName := ⟨"one", "one"⟩
def ops : TypeOps := fun q => if q = key then some 0 else none
def S := Signature.empty ops

theorem old (r s) (h : S.lookup r = some s) : s.type.avoids key := nomatch h

def yes : Term (n := 0) S [] (.arr .bool .bool) := hol4%[fun b => b]

def one : TypeDefinition S :=
  hol4_type%["one"$"one", "rep_one", "abs_one" using old := yes]

def inhabitant : Definition one.target :=
  hol4_def%["one"$"one" : Scheme.ground one.ty := [.choice (.lam one.ty (.bool true))]]

theorem witness : one.Admissible ∅ :=
  one.admissible_of_witness (.bool true) (fun _ _ => rfl)

example : check key old yes "rep" "rep" = none := rfl

def circular : Term S [] (.arr one.ty .bool) := .lam one.ty (.bool true)

example : check key old circular "rep" "abs" = none := rfl

def empty : TypeDefinition S :=
  hol4_type%["one"$"one", "rep_one", "abs_one" using old := (.lam .bool (.bool false) : Term S [] (.arr .bool .bool))]

example (X : Model empty.target) : ¬(empty.inverse.closed X = true ∧ empty.rangeEq.closed X = true) := by
  rintro ⟨hi, hr⟩
  obtain ⟨_, h⟩ := empty.necessary X hi hr
  exact Bool.false_ne_true h

theorem unique (X : Model one.target) (hi : one.inverse.closed X = true) (hr : one.rangeEq.closed X = true)
    (x y : Value X.families one.ty) : x = y := by
  have e (v : Value X.families one.ty) : one.repr.closed X v = true :=
    (one.image X hi hr _).2 ⟨v, rfl⟩
  exact one.injective X hi ((e x).trans (e y).symm)

def law : Sentence inhabitant.target :=
  hol4%[∀ x, x = [inhabitant.ref Fin.elim0]]

theorem holds (X : Model inhabitant.target) (hi : one.inverse.closed (X.reduct inhabitant.inclusion) = true)
    (hr : one.rangeEq.closed (X.reduct inhabitant.inclusion) = true) : law.closed X = true := by
  apply (Term.denote_all_iff _ _ _).2
  exact fun x => (Term.denote_eq_iff _ _ _ _).2 (unique (X.reduct inhabitant.inclusion) hi hr x _)

/-- Initially even the reserved slot can have a different cardinality. -/
def parent : Model S := Model.empty {
  op _ k h _ := by
    have e : k = 0 := by unfold ops at h; split at h <;> simp_all
    subst k; exact ⟨Nat, 0⟩
}

theorem exists_model :
    ∃ X : Model inhabitant.target, law.closed X = true ∧ (inhabitant.equation Fin.elim0).closed X = true ∧
      one.inverse.closed (X.reduct inhabitant.inclusion) = true ∧
      one.rangeEq.closed (X.reduct inhabitant.inclusion) = true := by
  obtain ⟨Y, _, hi, hr⟩ := (one.expands_iff parent).2 ⟨true, rfl⟩
  have e := inhabitant.reduct_expand Y
  exact ⟨inhabitant.expand Y, holds _ (e.symm ▸ hi) (e.symm ▸ hr), inhabitant.expand_models _ _, e.symm ▸ hi, e.symm ▸ hr⟩

end Silmaril.Logic.HOL4.TypeDefinition.Examples
