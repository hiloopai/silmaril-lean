module

public import Silmaril.Logic.Lem.Library.Structural.Description.HOL4.Defs
public import Silmaril.Logic.Lem.Library.Structural.Description

public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Proofs
open Lem.Library.Structural.Description (unique)

variable {O : TypeOps} (B : Library O) (fresh : O head = none)
  (A : Ty (pin B fresh).ops 0) {Γ : List (Ty (pin B fresh).ops 0)}

variable {B fresh} (X : Model (sig B fresh)) (ρ : Env X.families Γ)
  (p : Value X.families A → Bool)

private def push {X : Model (sig B fresh)} (C : Ty (pin B fresh).ops 0) (x : Value X.families C)
    (env : Env X.families Γ) : Env X.families (C :: Γ) :=
  @HOL.extendBoundEnv _ X.families.toHOL _ _ C.lower x env

private theorem branch_eq (t : Bool) (a b : Value X.families (optionTy B fresh A)) :
    (branch B fresh A).denote X ρ t a b = if t then a else b := by
  let _ := X.families.toHOL
  let env := push (optionTy B fresh A) b
    (push (optionTy B fresh A) a (push .bool t ρ))
  let f : Term (sig B fresh) (optionTy B fresh A :: optionTy B fresh A :: .bool :: Γ)
      (.arr (optionTy B fresh A) .bool) :=
    hol4%[t a b ⊢ fun x => (t = [.bool true] → x = a) ∧ (t = [.bool false] → x = b)]
  have good (x) : f.denote X env x = true ↔ x = (if t then a else b) := by
    erw [Term.denote_conj_iff, Term.denote_implies_iff, Term.denote_implies_iff]
    erw [Term.denote_eq_iff, Term.denote_eq_iff, Term.denote_eq_iff, Term.denote_eq_iff]
    change ((t = true → x = a) ∧ (t = false → x = b)) ↔ _
    cases t <;> simp
  exact (good _).mp (HOL.chooseValue_spec (f.denote X env) _ ((good _).mpr rfl))

private theorem test_iff (x : Value X.families A) :
    (singletonTest B fresh A).denote X ρ p x = true ↔ unique p = some x := by
  erw [Term.denote_conj_iff, Term.denote_all_iff]
  conv_lhs => rhs; intro y; erw [Term.denote_implies_iff, Term.denote_eq_iff]
  exact (Lem.Library.Structural.Description.some_iff p x).symm

theorem description_eq :
    (descriptionT B fresh A).denote X ρ p =
      (unique p).elim ((noneT B fresh A).closed X) ((someT B fresh A).closed X) := by
  let _ := X.families.toHOL
  let env := push (.arr A .bool) p ρ
  let q := (singletonTest B fresh A).denote X env p
  let y := HOL.chooseValue A.lower q
  let env' := push (.arr A .bool) q env
  change (branch B fresh A).denote X env' (q y) ((someT B fresh A).closed X y)
    ((noneT B fresh A).closed X) = _
  erw [branch_eq A X env']
  cases e : unique p with
  | none =>
    have no : q y ≠ true := by
      intro h; have contra := (test_iff A X env p y).1 h; rw [e] at contra; cases contra
    exact ite_eq_right no
  | some x =>
    have yes : q y = true := HOL.chooseValue_spec q x ((test_iff A X env p x).2 e)
    have eq : y = x := Option.some.inj (((test_iff A X env p y).1 yes).symm.trans e)
    erw [ite_eq_left yes, eq]; rfl

private theorem elim_iff {α β : Type} (n : β) (j : α → β) :
    (∀ (p : α → Bool) x, (unique p).elim n j = j x ↔ unique p = some x) ↔
      Function.Injective j ∧ ∀ x, j x ≠ n := by
  classical
  constructor
  · intro h
    constructor
    · intro x y eq
      let p := fun z => decide (x = z)
      have one : unique p = some x := (Lem.Library.Structural.Description.some_iff _ _).2
        ⟨decide_eq_true rfl, fun _ hy => of_decide_eq_true hy⟩
      rw [← Option.some.injEq, ← one]
      exact (h p y).1 (one ▸ eq)
    · intro x eq
      have no : unique (fun _ : α => false) = none :=
        (Lem.Library.Structural.Description.none_iff _).2 (by simp)
      have k := h (fun _ => false) x
      rw [no] at k
      cases k.mp eq.symm
  · rintro ⟨inj, dis⟩ p x
    cases unique p with
    | none => simp [Ne.symm (dis x)]
    | some y => simp [inj.eq_iff]

private theorem distinct_iff :
    (distinctLaw B fresh A).closed X = true ↔ Distinct (X.reduct (inclusion B fresh)) A := by
  erw [Term.denote_conj_iff, Term.denote_all_iff, Term.denote_all_iff]
  let j := (someT B fresh A).closed X
  let n := (noneT B fresh A).closed X
  change _ ↔ Function.Injective j ∧ ∀ x, j x ≠ n
  apply and_congr
  · unfold Function.Injective
    refine forall_congr' fun x => ?_
    erw [Term.denote_all_iff]
    refine forall_congr' fun y => ?_
    erw [Term.denote_eq_iff, Bool.eq_iff_iff, Term.denote_eq_iff, Term.denote_eq_iff]
    exact ⟨Iff.mp, fun h => ⟨h, congrArg j⟩⟩
  · refine forall_congr' fun x => ?_
    erw [Term.denote_eq_iff, Bool.eq_iff_iff, Term.denote_eq_iff]
    change (j x = n ↔ false = true) ↔ _
    simp

theorem law_iff :
    (descriptionLaw B fresh A).closed X = true ↔ Distinct (X.reduct (inclusion B fresh)) A := by
  let _ := X.families.toHOL
  refine Iff.trans ?_ (elim_iff ((noneT B fresh A).closed X) ((someT B fresh A).closed X))
  erw [Term.denote_all_iff]
  refine forall_congr' fun q => ?_
  erw [Term.denote_all_iff]
  refine forall_congr' fun x => ?_
  erw [Term.denote_eq_iff, Bool.eq_iff_iff, Term.denote_eq_iff]
  let env := push A x (push (.arr A .bool) q (Γ := []) (@HOL.emptyBoundEnv _ X.families.toHOL))
  change ((descriptionT B fresh A).denote X env q = (someT B fresh A).closed X x ↔
    (singletonTest B fresh A).denote X env q x = true) ↔ _
  erw [description_eq A X env, test_iff]

theorem sentences :
    (descriptionLaw B fresh A).closed X = (distinctLaw B fresh A).closed X :=
  Bool.eq_iff_iff.mpr ((law_iff A X).trans (distinct_iff A X).symm)

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Proofs
