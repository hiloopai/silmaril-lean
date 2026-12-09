module

public import Silmaril.Logic.ACL2.Translated.Mbe.Thms
public import Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.Guards.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Mbe.Upstream

open Standard Guards Source

def carName : Name := ⟨"COMMON-LISP", "CAR"⟩
def conspName : Name := ⟨"COMMON-LISP", "CONSP"⟩
def integerpName : Name := ⟨"COMMON-LISP", "INTEGERP"⟩
def ifixName : Name := ⟨"ACL2", "IFIX"⟩
def numberpName : Name := ⟨"ACL2", "ACL2-NUMBERP"⟩
def notName : Name := ⟨"COMMON-LISP", "NOT"⟩

/-- RETURN-LAST with arity three; CAR, CONSP, INTEGERP, IFIX, ACL2-NUMBERP and NOT, each unary. -/
def signature : Signature :=
  ⟨fun f => if f = returnLastName then some 3
    else if f = carName ∨ f = conspName ∨ f = integerpName ∨ f = ifixName ∨ f = numberpName ∨
      f = notName then some 1 else none⟩

/-- RETURN-LAST returns its last argument; the unary functions have their supplied
standard-object meanings. -/
def interpretation : Interpretation signature := fun {n} f args =>
  if h3 : n = 3 then args (Fin.cast h3.symm 2)
  else if h1 : n = 1 then
    let x := args (Fin.cast h1.symm 0)
    if f.val = carName then x.car
    else if f.val = conspName then Object.ofBool x.consp
    else if f.val = integerpName then Object.ofBool x.integerp
    else if f.val = ifixName then x.ifix
    else if f.val = numberpName then Object.ofBool x.numberp
    else x.logicalNot
  else .nil

theorem returnLastLaw : ReturnLastLaw interpretation := fun _ _ => rfl

/-- The quoted tag MBE1-RAW as an object. -/
def mbeTag : Object := .symbol ((Symbol.ofName? mbeName).get (by decide))

/-- Supplied guards: BINARY-+ needs numbers, CAR a cons or NIL, and RETURN-LAST at MBE1-RAW the
equality of its last two arguments, as ACL2 records. -/
def guards : GuardTable signature where
  primitive
    | .binaryAdd, args => (args 0).numberp && (args 1).numberp
    | _, _ => true
  external {n} f args :=
    if h3 : n = 3 then
      if args (Fin.cast h3.symm 0) = mbeTag then
        decide (args (Fin.cast h3.symm 2) = args (Fin.cast h3.symm 1))
      else true
    else if h1 : n = 1 then
      if f.val = carName then
        let x := args (Fin.cast h1.symm 0)
        x.consp || decide (x = Object.nil)
      else true
    else true

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

/-! Checked correspondence with ACL2's exported definitions and guards. -/

/-- The supplied RETURN-LAST is ACL2's exported logical definition, `LAST-ARG`. -/
theorem returnLast_definition (args : Fin 3 → Object) :
    interpretation ⟨returnLastName, rfl⟩ args =
      (lowered returnLastDefinitionFormals returnLastDefinition rfl).eval interpretation
        (scope := returnLastDefinitionFormals) args := rfl

/-- At an `mbe`, ACL2's exported RETURN-LAST guard is exactly the equality of the two branches. -/
theorem returnLast_guard (eager last : Object) :
    (lowered returnLastGuardFormals returnLastGuard rfl).eval interpretation
        (fun i => if i.val = 0 then mbeTag else if i.val = 1 then eager else last) ≠ Object.nil ↔
      last = eager := by
  change (if mbeTag.equal mbeTag = Object.nil then Object.truth else last.equal eager) ≠ Object.nil ↔ _
  have tag : mbeTag.equal mbeTag = Object.truth := by decide
  rw [tag]
  by_cases h : last = eager
  · subst h
    simp [Object.equal, Object.ofBool]
  · simp [Object.equal, Object.ofBool, h]

theorem ifix_of_integerp {x : Object} (h : x.integerp = true) : x.ifix = x := by
  unfold Object.integerp at h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  rw [Object.ifix, hn, Option.getD_some, (Object.integerValue?_eq_some_iff x n).1 hn]

theorem ifix_of_not_integerp {x : Object} (h : x.integerp = false) : x.ifix = .integer 0 := by
  unfold Object.integerp at h
  have none : x.integerValue? = none := by
    cases hv : x.integerValue? <;> simp_all
  rw [Object.ifix, none, Option.getD_none]

/-- The supplied IFIX is ACL2's exported definition `(if (integerp x) x '0)`, given the supplied
INTEGERP. -/
theorem ifix_definition (x : Object) :
    interpretation ⟨ifixName, rfl⟩ (fun _ => x) =
      (lowered ifixDefinitionFormals ifixDefinition rfl).eval interpretation (fun _ => x) := by
  change x.ifix = if Object.ofBool x.integerp = Object.nil then Object.integer 0 else x
  cases h : x.integerp
  · simp [ifix_of_not_integerp h, Object.ofBool]
  · have truth : Object.truth ≠ Object.nil := by decide
    simp [ifix_of_integerp h, Object.ofBool, truth]

/-! The four definitions, lowered by the existing checker. -/

def carG := lowered mbeCarFormals mbeCarGuard rfl
def carB := lowered mbeCarFormals mbeCarBody rfl
def fixG := lowered mbeFixFormals mbeFixGuard rfl
def fixB := lowered mbeFixFormals mbeFixBody rfl
def logicG := lowered mbeLogicFormals mbeLogicGuard rfl
def logicB := lowered mbeLogicFormals mbeLogicBody rfl
def badG := lowered mbeBadFormals mbeBadGuard rfl
def badB := lowered mbeBadFormals mbeBadBody rfl

/-- Logical elaboration uses the `:logic` code: each body evaluates as ACL2's
`remove-guard-holders` of it. -/
theorem logical_elaboration :
    (∀ env, carB.eval interpretation env = (lowered mbeCarFormals mbeCarLogic rfl).eval interpretation env) ∧
    (∀ env, fixB.eval interpretation env = (lowered mbeFixFormals mbeFixLogic rfl).eval interpretation env) ∧
    (∀ env, logicB.eval interpretation env =
      (lowered mbeLogicFormals mbeLogicLogic rfl).eval interpretation env) ∧
    (∀ env, badB.eval interpretation env = (lowered mbeBadFormals mbeBadLogic rfl).eval interpretation env) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem car_nil_of_not_consp {x : Object} (h : x.consp = false) : x.car = Object.nil := by
  cases x <;> first | rfl | simp [Object.consp] at h

/-- `(mbe :logic (if (consp x) (car x) 'nil) :exec (car x))` under its guard. -/
theorem car_verified : Mbe.Verified interpretation guards carG carB := by
  intro env
  have obligations : execObligation interpretation guards env carB =
      ((env ⟨0, by decide⟩).consp || decide (env ⟨0, by decide⟩ = Object.nil)) := rfl
  have equalities : mbeEquality interpretation env carB =
      decide ((env ⟨0, by decide⟩).car = if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil
        then Object.nil else (env ⟨0, by decide⟩).car) := rfl
  have guard : carG.eval interpretation env = if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil
      then (env ⟨0, by decide⟩).equal Object.nil else Object.truth := rfl
  have guardObligations : execObligation interpretation guards env carG =
      (if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then true else true) := rfl
  have guardEqualities : mbeEquality interpretation env carG =
      (if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then true else true) := rfl
  refine ⟨by rw [guardObligations]; split <;> rfl, by rw [guardEqualities]; split <;> rfl, fun h => ?_⟩
  rw [obligations, equalities]
  rw [guard] at h
  cases hc : (env ⟨0, by decide⟩).consp
  · have nil : env ⟨0, by decide⟩ = Object.nil := by
      by_contra ne
      apply h
      simp [hc, Object.ofBool, Object.equal, ne]
    simp [nil, Object.ofBool]
    rfl
  · have truth : Object.truth ≠ Object.nil := by decide
    simp [Object.ofBool, truth]

/-- `(mbe :logic (ifix x) :exec x)`: the equality needs the guard `(integerp x)`. -/
theorem fix_verified : Mbe.Verified interpretation guards fixG fixB := by
  intro env
  have equalities : mbeEquality interpretation env fixB =
      decide (env ⟨0, by decide⟩ = (env ⟨0, by decide⟩).ifix) := rfl
  have guard : fixG.eval interpretation env = Object.ofBool (env ⟨0, by decide⟩).integerp := rfl
  refine ⟨rfl, rfl, fun h => ⟨rfl, ?_⟩⟩
  rw [equalities]
  rw [guard] at h
  cases hi : (env ⟨0, by decide⟩).integerp
  · simp [hi, Object.ofBool] at h
  · simp [ifix_of_integerp hi]

/-- `(mbe :logic (car x) :exec (if (consp x) (car x) 'nil))` under guard `t`. The `:logic` CAR is
never executed, so its guard is not an obligation. -/
theorem logic_verified : Mbe.Verified interpretation guards logicG logicB := by
  intro env
  have obligations : execObligation interpretation guards env logicB =
      (if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then true
      else ((env ⟨0, by decide⟩).consp || decide (env ⟨0, by decide⟩ = Object.nil))) := rfl
  have equalities : mbeEquality interpretation env logicB =
      ((if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then true else true) &&
        decide ((if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then Object.nil
          else (env ⟨0, by decide⟩).car) = (env ⟨0, by decide⟩).car)) := rfl
  refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩⟩
  · rw [obligations]
    cases hc : (env ⟨0, by decide⟩).consp <;> simp [Object.ofBool]
  · rw [equalities]
    cases hc : (env ⟨0, by decide⟩).consp
    · simp [Object.ofBool, car_nil_of_not_consp hc]
    · have truth : Object.truth ≠ Object.nil := by decide
      simp [Object.ofBool, truth]

/-- The generic guard layer, which executes and checks both branches, rejects that definition:
at `x = 3` the `:logic` CAR violates its guard. -/
theorem logic_generic_rejected : ¬ Guards.Verified interpretation guards logicG logicB := by
  intro verified
  have := (verified fun _ => Object.integer 3).2 (by decide)
  exact absurd this (by decide)

theorem add_integers (a b : Int) :
    (Object.integer a).binaryAdd (.integer b) = .integer (a + b) := by
  simp only [Object.binaryAdd, Object.integer, Object.real, Object.imag, Object.ofParts]
  norm_num

/-- `(mbe :logic (binary-+ x '1) :exec (binary-+ x '2))`: the `:exec` guards hold, but the equality
fails at `x = 0`. -/
theorem bad_not_verified : ¬ Mbe.Verified interpretation guards badG badB := by
  intro verified
  have := ((verified fun _ => Object.integer 0).2.2 (by decide)).2
  have equalities : mbeEquality interpretation (fun _ => Object.integer 0) badB =
      decide ((Object.integer 0).binaryAdd (.integer 2) = (Object.integer 0).binaryAdd (.integer 1)) := rfl
  rw [equalities, add_integers, add_integers] at this
  exact absurd this (by decide)

/-- Its `:exec` obligations hold, and execution at `x = 0` returns the `:exec` value, which
differs from the logical value. -/
theorem bad_execution :
    execObligation interpretation guards (fun _ => Object.integer 0) badB = true ∧
      execute interpretation guards (fun _ => Object.integer 0) badB = some (.integer 2) ∧
      badB.eval interpretation (fun _ => Object.integer 0) = .integer 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · change some ((Object.integer 0).binaryAdd (.integer 2)) = _
    rw [add_integers]
    rfl
  · change (Object.integer 0).binaryAdd (.integer 1) = _
    rw [add_integers]
    rfl

/-! Agreement with ACL2's guard status and guard-conjecture clauses. -/

def literalHolds (formals : List Name) (literal : Raw) (env : Fin formals.length → Object) : Prop :=
  match lower signature formals literal with
  | some c => c.eval interpretation env ≠ Object.nil
  | none => False

def ClausesHold (formals : List Name) (clauses : List (List Raw)) : Prop :=
  ∀ env : Fin formals.length → Object, ∀ clause ∈ clauses, ∃ literal ∈ clause, literalHolds formals literal env

theorem car_clauses : ClausesHold mbeCarFormals mbeCarClauses := by
  intro env clause h
  simp only [mbeCarClauses, List.mem_singleton] at h
  subst h
  by_cases nil : env ⟨0, by decide⟩ = Object.nil
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    show ((if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil then Object.nil
      else (env ⟨0, by decide⟩).car).equal (env ⟨0, by decide⟩).car) ≠ Object.nil
    rw [nil]
    decide
  · refine ⟨_, List.mem_cons_self, ?_⟩
    show ((env ⟨0, by decide⟩).equal Object.nil).logicalNot ≠ Object.nil
    simp [Object.logicalNot, Object.equal, Object.ofBool, nil]

theorem fix_clauses : ClausesHold mbeFixFormals mbeFixClauses := by
  intro env clause h
  simp only [mbeFixClauses, List.mem_singleton] at h
  subst h
  cases hi : (env ⟨0, by decide⟩).integerp
  · refine ⟨_, List.mem_cons_self, ?_⟩
    show (Object.ofBool (env ⟨0, by decide⟩).integerp).logicalNot ≠ Object.nil
    rw [hi]
    decide
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    show ((env ⟨0, by decide⟩).ifix.equal (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [ifix_of_integerp hi]
    simp [Object.equal, Object.ofBool]

theorem logic_clauses : ClausesHold mbeLogicFormals mbeLogicClauses := by
  intro env clause h
  simp only [mbeLogicClauses, List.mem_singleton] at h
  subst h
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  show ((env ⟨0, by decide⟩).car.equal (if Object.ofBool (env ⟨0, by decide⟩).consp = Object.nil
    then Object.nil else (env ⟨0, by decide⟩).car)) ≠ Object.nil
  cases hc : (env ⟨0, by decide⟩).consp
  · simp [Object.ofBool, car_nil_of_not_consp hc, Object.equal]
  · have truth : Object.truth ≠ Object.nil := by decide
    simp [Object.ofBool, truth, Object.equal]

theorem bad_clauses : ¬ ClausesHold mbeBadFormals mbeBadClauses := by
  intro hold
  obtain ⟨literal, h, holds⟩ := hold (fun _ => Object.integer 0) _ (List.mem_singleton_self _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact holds (by decide)
  · apply holds
    show ((Object.integer 0).binaryAdd (.integer 1)).equal ((Object.integer 0).binaryAdd (.integer 2)) =
      Object.nil
    rw [add_integers, add_integers]
    decide

/-- On all four definitions, the Lean outcome is ACL2's recorded guard status, and `Verified`
holds exactly when ACL2's guard-conjecture clauses do. -/
theorem acl2_agreement :
    (Mbe.Verified interpretation guards carG carB ↔ ClausesHold mbeCarFormals mbeCarClauses) ∧
      mbeCarCompliant ∧
    (Mbe.Verified interpretation guards fixG fixB ↔ ClausesHold mbeFixFormals mbeFixClauses) ∧
      mbeFixCompliant ∧
    (Mbe.Verified interpretation guards logicG logicB ↔ ClausesHold mbeLogicFormals mbeLogicClauses) ∧
      mbeLogicCompliant ∧
    (Mbe.Verified interpretation guards badG badB ↔ ClausesHold mbeBadFormals mbeBadClauses) ∧
      !mbeBadCompliant :=
  ⟨⟨fun _ => car_clauses, fun _ => car_verified⟩, rfl,
   ⟨fun _ => fix_clauses, fun _ => fix_verified⟩, rfl,
   ⟨fun _ => logic_clauses, fun _ => logic_verified⟩, rfl,
   ⟨fun h => absurd h bad_not_verified, fun h => absurd h bad_clauses⟩, rfl⟩

/-- Execution of `silmaril-mbe-fix` runs `x` and agrees with the logical `(ifix x)` on integers. -/
theorem fix_execution (env : Fin mbeFixFormals.length → Object)
    (h : (env ⟨0, by decide⟩).integerp = true) :
    execute interpretation guards env fixB = some (fixB.eval interpretation env) := by
  refine execute_of_verified interpretation guards returnLastLaw fix_verified env ?_
  show Object.ofBool (env ⟨0, by decide⟩).integerp ≠ Object.nil
  rw [h]
  decide

end Silmaril.Logic.ACL2.Translated.Mbe.Upstream
