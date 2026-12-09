module

public import Silmaril.Logic.ACL2.Translated.Guards.Thms
public import Silmaril.Logic.ACL2.Translated.Guards.Upstream.Source
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Guards.Upstream

open Standard Source

def numberpName : Name := ⟨"ACL2", "ACL2-NUMBERP"⟩
def conspName : Name := ⟨"COMMON-LISP", "CONSP"⟩
def carName : Name := ⟨"COMMON-LISP", "CAR"⟩
def notName : Name := ⟨"COMMON-LISP", "NOT"⟩

/-- ACL2-NUMBERP, CONSP, CAR and NOT, each unary. -/
def signature : Signature :=
  ⟨fun f => if f = numberpName ∨ f = conspName ∨ f = carName ∨ f = notName then some 1 else none⟩

/-- The supplied standard-object meanings of the four declared functions. -/
def interpretation : Interpretation signature := fun {n} f args =>
  if h : n = 1 then
    let x := args (Fin.cast h.symm 0)
    if f.val = numberpName then Object.ofBool x.numberp
    else if f.val = conspName then Object.ofBool x.consp
    else if f.val = carName then x.car
    else x.logicalNot
  else .nil

/-- The supplied guard table: BINARY-+ needs two numbers, CAR a cons or NIL, the rest nothing. -/
def guards : GuardTable signature where
  primitive
    | .binaryAdd, args => (args 0).numberp && (args 1).numberp
    | _, _ => true
  external {n} f args :=
    if h : n = 1 then
      if f.val = carName then
        let x := args (Fin.cast h.symm 0)
        x.consp || decide (x = Object.nil)
      else true
    else true

/-- Every standard sum is a number. -/
theorem binaryAdd_numberp (x y : Object) : (x.binaryAdd y).numberp = true := by
  unfold Object.binaryAdd Object.ofParts
  split <;> rfl

theorem integer_numberp (n : Int) : (Object.integer n).numberp = true := rfl

theorem ofBool_eq_nil (b : Bool) : Object.ofBool b = Object.nil ↔ b = false := by
  cases b <;> decide

/-- A guard-conjecture literal holds when it lowers and evaluates to non-NIL. -/
def literalHolds (formals : List Name) (literal : Raw) (env : Fin formals.length → Object) : Prop :=
  match lower signature formals literal with
  | some c => c.eval interpretation env ≠ Object.nil
  | none => False

/-- ACL2's clauses hold: every clause has a literal that holds. -/
def ClausesHold (formals : List Name) (clauses : List (List Raw)) : Prop :=
  ∀ env : Fin formals.length → Object, ∀ clause ∈ clauses, ∃ literal ∈ clause, literalHolds formals literal env

/-! Callee guards. Each supplied predicate agrees with evaluating ACL2's exported guard term, given
the supplied meanings of ACL2-NUMBERP, CONSP and NOT. -/

def guardTerm (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

theorem binaryAdd_guard (x y : Object) :
    guards.primitive .binaryAdd (fun i => if i = 0 then x else y) = true ↔
      (guardTerm binaryAddGuardFormals binaryAddGuard rfl).eval interpretation
        (fun i => if i.val = 0 then x else y) ≠ Object.nil := by
  change ((x.numberp && y.numberp) = true) ↔
    (if Object.ofBool x.numberp = Object.nil then Object.nil else Object.ofBool y.numberp) ≠ Object.nil
  cases x.numberp <;> cases y.numberp <;> decide

theorem car_guard (x : Object) :
    guards.external ⟨carName, rfl⟩ (fun _ => x) = true ↔
      (guardTerm carGuardFormals carGuard rfl).eval interpretation (fun _ => x) ≠ Object.nil := by
  change ((x.consp || decide (x = Object.nil)) = true) ↔
    (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.truth) ≠ Object.nil
  cases hc : x.consp
  · by_cases hn : x = Object.nil
    · subst hn; decide
    · simp [hn, Object.ofBool, Object.equal]
  · have truth : Object.truth ≠ Object.nil := by decide
    simp [Object.ofBool, truth]

/-- The remaining exported guards are `'T`, and the supplied guards are constantly true. -/
theorem trivial_guards :
    (∀ args, guards.primitive .cons args = true) ∧ (∀ args, guards.primitive .equal args = true) ∧
      (∀ args, guards.external ⟨numberpName, rfl⟩ args = true) ∧
      (∀ args, guards.external ⟨conspName, rfl⟩ args = true) ∧
      (∀ args, guards.external ⟨notName, rfl⟩ args = true) ∧
      consGuard = .quote (.symbol ⟨"COMMON-LISP", "T"⟩) ∧ equalGuard = consGuard ∧
      numberpGuard = consGuard ∧ conspGuard = consGuard ∧ notGuard = consGuard :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! The five definitions, lowered by the existing checker. -/

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

def addG := lowered addFormals addGuard rfl
def addB := lowered addFormals addBody rfl
def condG := lowered condFormals condGuard rfl
def condB := lowered condFormals condBody rfl
def boundG := lowered boundFormals boundGuard rfl
def boundB := lowered boundFormals boundBody rfl
def listG := lowered listFormals listGuard rfl
def listB := lowered listFormals listBody rfl
def badG := lowered badFormals badGuard rfl
def badB := lowered badFormals badBody rfl

/-- `(binary-+ x y)` under `(and (acl2-numberp x) (acl2-numberp y))`. -/
theorem add_verified : Verified interpretation guards addG addB := by
  intro env
  have guard : addG.eval interpretation env =
      if Object.ofBool (env ⟨0, by decide⟩).numberp = Object.nil then Object.nil else Object.ofBool (env ⟨1, by decide⟩).numberp := rfl
  have guardObligation : obligation interpretation guards (scope := addFormals) env addG =
      if Object.ofBool (env ⟨0, by decide⟩).numberp = Object.nil then true else true := rfl
  have body : obligation interpretation guards (scope := addFormals) env addB =
      ((env ⟨0, by decide⟩).numberp && (env ⟨1, by decide⟩).numberp) := rfl
  refine ⟨by rw [guardObligation]; split <;> rfl, fun h => ?_⟩
  rw [body]
  rw [guard] at h
  cases h0 : (env ⟨0, by decide⟩).numberp <;> cases h1 : (env ⟨1, by decide⟩).numberp <;> simp_all [Object.ofBool]

/-- The IF test `(acl2-numberp x)` discharges the guard of `(binary-+ x '1)` in its branch. -/
theorem cond_verified : Verified interpretation guards condG condB := by
  intro env
  have body : obligation interpretation guards (scope := condFormals) env condB =
      if Object.ofBool (env ⟨0, by decide⟩).numberp = Object.nil then true
      else ((env ⟨0, by decide⟩).numberp && (Object.integer 1).numberp) := rfl
  refine ⟨rfl, fun _ => ?_⟩
  rw [body, integer_numberp]
  cases h0 : (env ⟨0, by decide⟩).numberp <;> simp [Object.ofBool]

/-- The closed lambda binds `z` to `(binary-+ x '1)`, whose value is a number. -/
theorem bound_verified : Verified interpretation guards boundG boundB := by
  intro env
  have body : obligation interpretation guards (scope := boundFormals) env boundB =
      ((((env ⟨0, by decide⟩).numberp && (Object.integer 1).numberp) && true) &&
        (((env ⟨0, by decide⟩).binaryAdd (.integer 1)).numberp &&
          ((env ⟨0, by decide⟩).binaryAdd (.integer 1)).numberp)) := rfl
  have guard : boundG.eval interpretation env = Object.ofBool (env ⟨0, by decide⟩).numberp := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [body, binaryAdd_numberp, integer_numberp]
  rw [guard] at h
  cases h0 : (env ⟨0, by decide⟩).numberp <;> simp_all [Object.ofBool]

/-- The IF test `(consp x)` discharges the guard of `(car x)` in its branch. -/
theorem list_verified : Verified interpretation guards listG listB := by
  intro env
  have body : obligation interpretation guards (scope := listFormals) env listB =
      if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then true
      else ((env ⟨0, by decide⟩).consp || decide (env ⟨0, by decide⟩ = Object.nil)) := rfl
  refine ⟨rfl, fun _ => ?_⟩
  rw [body]
  cases h0 : (env ⟨0, by decide⟩).consp <;> simp [Object.ofBool]

/-- `(binary-+ x '1)` under guard `t` is not verified: its obligation fails at `x = NIL`. -/
theorem bad_not_verified : ¬ Verified interpretation guards badG badB := by
  intro verified
  have := (verified fun _ => Object.nil).2 (by decide)
  exact absurd this (by decide)

/-- Guarded execution of that body stops at `x = NIL`; total evaluation does not. -/
theorem bad_guarded :
    guarded interpretation guards (scope := badFormals) (fun _ => Object.nil) badB = none ∧
      badB.eval interpretation (fun _ => Object.nil) = Object.nil.binaryAdd (.integer 1) :=
  ⟨rfl, rfl⟩

/-! Agreement with ACL2. Each Lean outcome matches ACL2's recorded guard status, and its
guard-conjecture clauses hold exactly when the Lean obligations do. -/

theorem add_acl2 : addCompliant = true ∧ ClausesHold addFormals addClauses :=
  ⟨rfl, fun _ _ h => nomatch h⟩

theorem cond_acl2 : condCompliant = true ∧ ClausesHold condFormals condClauses :=
  ⟨rfl, fun _ _ h => nomatch h⟩

theorem list_acl2 : listCompliant = true ∧ ClausesHold listFormals listClauses :=
  ⟨rfl, fun _ _ h => nomatch h⟩

theorem bound_acl2 : boundCompliant = true ∧ ClausesHold boundFormals boundClauses := by
  refine ⟨rfl, fun env clause h => ?_⟩
  simp only [boundClauses, List.mem_singleton] at h
  subst h
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
  show Object.ofBool ((env ⟨0, by decide⟩).binaryAdd (.integer 1)).numberp ≠ Object.nil
  rw [binaryAdd_numberp]
  decide

theorem bad_acl2 : badCompliant = false ∧ ¬ ClausesHold badFormals badClauses := by
  refine ⟨rfl, fun hold => ?_⟩
  obtain ⟨literal, h, holds⟩ := hold (fun _ => Object.nil) _ (List.mem_singleton_self _)
  simp only [List.mem_singleton] at h
  subst h
  exact holds (by decide)

/-- On all five definitions, the Lean verification outcome is ACL2's recorded guard status, and
it holds exactly when ACL2's guard-conjecture clauses hold. -/
theorem acl2_agreement :
    (Verified interpretation guards addG addB ↔ ClausesHold addFormals addClauses) ∧ addCompliant ∧
    (Verified interpretation guards condG condB ↔ ClausesHold condFormals condClauses) ∧ condCompliant ∧
    (Verified interpretation guards boundG boundB ↔ ClausesHold boundFormals boundClauses) ∧
      boundCompliant ∧
    (Verified interpretation guards listG listB ↔ ClausesHold listFormals listClauses) ∧ listCompliant ∧
    (Verified interpretation guards badG badB ↔ ClausesHold badFormals badClauses) ∧ !badCompliant :=
  ⟨⟨fun _ => add_acl2.2, fun _ => add_verified⟩, rfl,
   ⟨fun _ => cond_acl2.2, fun _ => cond_verified⟩, rfl,
   ⟨fun _ => bound_acl2.2, fun _ => bound_verified⟩, rfl,
   ⟨fun _ => list_acl2.2, fun _ => list_verified⟩, rfl,
   ⟨fun h => absurd h bad_not_verified, fun h => absurd h bad_acl2.2⟩, rfl⟩

/-- Guarded execution of a verified definition at an input meeting its guard agrees with total
evaluation; here `silmaril-guard-cond` on every input. -/
theorem cond_guarded (env : Fin condFormals.length → Object) :
    guarded interpretation guards env condB = some (condB.eval interpretation env) :=
  (guarded_of_verified interpretation guards cond_verified env).2
    (show Object.truth ≠ Object.nil by decide)

end Silmaril.Logic.ACL2.Translated.Guards.Upstream
