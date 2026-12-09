module

public import Silmaril.Logic.ACL2.Translated.RecursiveGuards.Thms
public import Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.Recursive.Defs
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Silmaril.Logic.ACL2.OrdinalAdmission.Defs
import Silmaril.Logic.ACL2.OrdinalAdmission.Thms
import Silmaril.Logic.ACL2.Recursive.Thms
public import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
import Silmaril.Logic.ACL2.Translated.Recursive.Thms
public import Silmaril.Logic.ACL2.Recursive.Activation.Thms

@[expose] public section

/-!
ACL2 8.7's SIL-COPY, copying a proper list, with its verified guard `(TRUE-LISTP X)`:

```
(if (endp x) 'nil (cons (car x) (sil-copy (cdr x))))
```

The definition is admitted by the existing recursive admission: `Translated.Recursive.lowerBody`
lowers the checked body, the CDR certificate checks the decrease of ACL2-COUNT, and
`OrdinalAdmission` gives the total function `copyTotal`. Its guard obligations are checked by
`Guards.Verified`, and `guarded_agrees` shows that guarded execution returns `copyTotal`.

Model assumptions: ENDP, CAR, CDR, CONSP, NOT, EQ, LISTP and TRUE-LISTP are supplied object
functions, each tied to ACL2's exported guard or logical body (`guard_table`, `callee_bodies`);
SIL-COPY is guarded by its own guard and interpreted by `copyTotal` (`copyCall`). SIL-COPY-WEAK,
the same body under `(LISTP X)`, is guarded by `(LISTP X)`; its guard verification fails here, as
ACL2's did.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream

open Standard Guards Source
open Translated.Recursive (conspName carName cdrName endpName eqName)

def trueListpName : Name := ⟨"ACL2", "TRUE-LISTP"⟩
def listpName : Name := ⟨"COMMON-LISP", "LISTP"⟩
def notName : Name := ⟨"COMMON-LISP", "NOT"⟩
def copyName : Name := ⟨"ACL2", "SIL-COPY"⟩
def weakName : Name := ⟨"ACL2", "SIL-COPY-WEAK"⟩

def unaryNames : List Name :=
  [endpName, carName, cdrName, conspName, notName, listpName, trueListpName, copyName, weakName]

/-- EQ is binary; the other callees are unary. CONS is a built-in primitive. -/
def signature : Signature :=
  ⟨fun f => if f = eqName then some 2 else if f ∈ unaryNames then some 1 else none⟩

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

/-! Admission of SIL-COPY by the existing recursive admission. -/

def members : Signature := Signature.empty.add copyName 1

theorem memberArity {k : Nat} (f : members.Symbol k) : 1 = k := by
  have h := f.property
  change (if f.val = copyName then some 1 else none) = some k at h
  split at h <;> simp_all

def copyB := lowered copyFormals copyBody rfl
def copyG := lowered copyFormals copyGuard rfl
def weakB := lowered weakFormals weakBody rfl
def weakG := lowered weakFormals weakGuard rfl

def copyLowered : Recursive.Body Signature.empty members 1 :=
  (Translated.Recursive.lowerBody members copyB).get rfl

def block : Recursive.Block Signature.empty where
  members := members
  fresh _ := rfl
  body f := memberArity f ▸ copyLowered

def self : block.members.Symbol 1 := ⟨copyName, rfl⟩

def certificate : Recursive.Certificate := .ite (.apply [.base, .cdr 0]) .base

def blockCertificate : Recursive.BlockCertificate block := fun _ => certificate

def measureArgument : Recursive.MeasureArgument block.members :=
  fun f => (0 : Fin 1).cast (memberArity f)

theorem accepted : blockCertificate.Accepted block measureArgument := by
  intro k f
  have hk : 1 = k := memberArity f
  subst k
  rfl

def oldModel : Model Signature.empty := ⟨objectPrimitives, fun f => nomatch f.property⟩

def measure : OrdinalAdmission.Measure block oldModel :=
  fun state => .natural (objectCdrSize.rank measureArgument state)

theorem terminates : OrdinalAdmission.Terminates block oldModel measure where
  valid _ := rfl
  decreases state :=
    (blockCertificate.terminates objectCdrSize measureArgument accepted state).mono
      fun next lt => by
        change (compare (objectCdrSize.rank measureArgument next)
          (objectCdrSize.rank measureArgument state) == .lt) = true
        exact beq_iff_eq.mpr (Nat.compare_eq_lt.mpr lt)

/-- The admitted total SIL-COPY. -/
def copyTotal (args : Fin 1 → Object) : Object :=
  terminates.model.interpret (block.symbol self) args

/-! The supplied callees and guards. -/

def unary (x : Object) (name : Name) : Object :=
  if name = endpName then Object.ofBool (!x.consp)
  else if name = carName then x.car
  else if name = cdrName then x.cdr
  else if name = conspName then Object.ofBool x.consp
  else if name = notName then Object.ofBool (decide (x = Object.nil))
  else if name = listpName then Object.ofBool (x.consp || decide (x = Object.nil))
  else if name = trueListpName then Object.ofBool x.trueListp
  else if name = copyName ∨ name = weakName then copyTotal (fun _ => x)
  else Object.nil

def interpretation : Interpretation signature := fun {n} f args =>
  if h : n = 1 then unary (args ((0 : Fin 1).cast h.symm)) f.val
  else if h : n = 2 then (args ((0 : Fin 2).cast h.symm)).equal (args ((1 : Fin 2).cast h.symm))
  else Object.nil

/-- A CONSP or NIL argument, the guard of ENDP, CAR and CDR (and LISTP's body). -/
def listGuard (x : Object) : Bool := x.consp || decide (x = Object.nil)

def guards : GuardTable signature where
  primitive
    | .binaryAdd, args => (args 0).numberp && (args 1).numberp
    | _, _ => true
  external {n} f args :=
    if h : n = 1 then
      let x := args ((0 : Fin 1).cast h.symm)
      if f.val = endpName ∨ f.val = carName ∨ f.val = cdrName then listGuard x
      else if f.val = copyName then x.trueListp
      else if f.val = weakName then listGuard x
      else true
    else true

theorem ofBool_ne_nil (b : Bool) : Object.ofBool b ≠ Object.nil ↔ b = true := by
  cases b <;> decide

theorem decide_ofBool (b : Bool) : decide (Object.ofBool b ≠ Object.nil) = b := by
  cases b <;> decide

theorem equal_nil (x : Object) : x.equal Object.nil = Object.ofBool (decide (x = Object.nil)) := rfl

theorem truth_ne_nil : Object.truth ≠ Object.nil := by decide

theorem listGuard_iff (x : Object) :
    listGuard x = true ↔
      (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.ofBool x.consp) ≠
        Object.nil := by
  cases h : x.consp
  · simp only [listGuard, h, Bool.false_or, equal_nil]
    change _ ↔ (if Object.nil = Object.nil then _ else _) ≠ _
    simp only [ite_true, ofBool_ne_nil]
  · simp only [listGuard, h, Bool.true_or, true_iff]
    change (if Object.truth = Object.nil then _ else Object.truth) ≠ Object.nil
    simp

/-- The supplied guards of ENDP, CAR and CDR are ACL2's exported guards. -/
theorem guard_table (x : Object) :
    (guards.external ⟨endpName, rfl⟩ (fun _ => x) = true ↔
      (lowered endpGuardFormals endpGuard rfl).eval interpretation (fun _ => x) ≠ Object.nil) ∧
    (guards.external ⟨carName, rfl⟩ (fun _ => x) = true ↔
      (lowered carGuardFormals carGuard rfl).eval interpretation (fun _ => x) ≠ Object.nil) ∧
    (guards.external ⟨cdrName, rfl⟩ (fun _ => x) = true ↔
      (lowered cdrGuardFormals cdrGuard rfl).eval interpretation (fun _ => x) ≠ Object.nil) := by
  have endp : (lowered endpGuardFormals endpGuard rfl).eval interpretation (fun _ => x) =
      (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.ofBool x.consp) := rfl
  have car : (lowered carGuardFormals carGuard rfl).eval interpretation (fun _ => x) =
      (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.truth) := rfl
  have cdr : (lowered cdrGuardFormals cdrGuard rfl).eval interpretation (fun _ => x) =
      (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.truth) := rfl
  have car' : (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.truth) =
      (if Object.ofBool x.consp = Object.nil then x.equal Object.nil else Object.ofBool x.consp) := by
    cases h : x.consp <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [endp]; exact listGuard_iff x
  · rw [car, car']; exact listGuard_iff x
  · rw [cdr, car']; exact listGuard_iff x

/-- The supplied TRUE-LISTP and LISTP satisfy ACL2's exported logical bodies. -/
theorem callee_bodies (x : Object) :
    (lowered trueListpGuardFormals trueListpBody rfl).eval interpretation (fun _ => x) =
        Object.ofBool x.trueListp ∧
      (lowered listpGuardFormals listpBody rfl).eval interpretation (fun _ => x) =
        Object.ofBool (listGuard x) := by
  constructor
  · change (if Object.ofBool x.consp = Object.nil then x.equal Object.nil
      else Object.ofBool x.cdr.trueListp) = _
    cases x <;> rfl
  · change (if Object.ofBool x.consp = Object.nil then x.equal Object.nil
      else Object.ofBool x.consp) = _
    cases h : x.consp
    · simp only [listGuard, h, Bool.false_or, equal_nil]; rfl
    · simp only [listGuard, h, Bool.true_or]; rfl

/-! SIL-COPY: the self-call laws, its source equation, verified guards and agreement. -/

def copySymbol : signature.Symbol copyFormals.length := ⟨copyName, rfl⟩

def x0 : Fin copyFormals.length := ⟨0, by decide⟩

theorem only_x0 (i : Fin 1) : (i : Nat) = 0 := Nat.lt_one_iff.mp i.isLt

theorem copyCall : SelfCall interpretation guards copyG copySymbol copyTotal where
  guarded args := by
    change (args x0).trueListp = decide (Object.ofBool (args x0).trueListp ≠ Object.nil)
    rw [decide_ofBool]
  admitted args := by
    change copyTotal (fun _ => args x0) = copyTotal args
    exact congrArg copyTotal (funext fun i => congrArg args (Fin.ext (only_x0 i).symm))

/-- The checked body, with the self-call answered by `copyTotal`, is the admitted body term. -/
theorem correspondence (env : Fin copyFormals.length → Object) :
    copyB.eval interpretation env = ((block.body self).toTerm block).eval terminates.model env := by
  change (if Object.ofBool (!(env x0).consp) = Object.nil then
      (env x0).car.cons (copyTotal (fun _ => (env x0).cdr))
    else Object.nil) =
    (if Object.ofBool (env x0).consp = Object.nil then Object.nil
    else (env x0).car.cons (terminates.model.interpret (block.symbol self) _))
  cases (env x0).consp with
  | false => rfl
  | true =>
    change (env x0).car.cons (copyTotal (fun _ => (env x0).cdr)) =
      (env x0).car.cons (terminates.model.interpret (block.symbol self) _)
    refine congrArg (fun args : Fin 1 → Object =>
      (env x0).car.cons (terminates.model.interpret (block.symbol self) args)) ?_
    exact funext fun j => Fin.cases rfl (fun k => k.elim0) j

/-- The admitted SIL-COPY satisfies the exported body for every input. -/
theorem copy_equation (env : Fin copyFormals.length → Object) :
    copyB.eval interpretation env = copyTotal env :=
  (correspondence env).trans
    ((Sentence.holds_eq terminates.model _ _).1 (terminates.equation_holds self) env).symm

theorem trueListp_cases {x : Object} (h : x.trueListp = true) :
    x = Object.nil ∨ ∃ head tail, x = .cons head tail ∧ tail.trueListp = true := by
  cases x with
  | cons head tail => exact .inr ⟨head, tail, rfl, h⟩
  | _ => exact .inl (of_decide_eq_true h)

/-- ACL2's three guard clauses, checked along both branches: the ENDP guard, then on the CONSP
branch the CAR and CDR guards and the recursive call's guard `(TRUE-LISTP (CDR X))`. -/
theorem copy_verified : Verified interpretation guards copyG copyB := by
  intro env
  have body : obligation interpretation guards env copyB =
      (((true && true) && listGuard (env x0)) &&
        if Object.ofBool (!(env x0).consp) = Object.nil then
          ((((true && true) && listGuard (env x0)) &&
            (((((true && true) && listGuard (env x0)) && true) && (env x0).cdr.trueListp) && true)) &&
              true)
        else true) := rfl
  have guard : copyG.eval interpretation env = Object.ofBool (env x0).trueListp := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  rw [body]
  rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
  · rw [nil]; rfl
  · rw [cons]
    simp [listGuard, Object.consp, Object.cdr, Object.ofBool, rest]

/-- Guarded execution of SIL-COPY's body from a proper list succeeds with the admitted total value.
The body runs once; its recursive call is checked against `(TRUE-LISTP (CDR X))` and answered by
`copyTotal`. -/
theorem copy_guarded (env : Fin copyFormals.length → Object) (h : (env x0).trueListp = true) :
    guarded interpretation guards env copyB = some (copyTotal env) :=
  guarded_agrees interpretation guards copy_verified copy_equation env
    (by change Object.ofBool (env x0).trueListp ≠ Object.nil; rw [h]; decide)

/-- The same at any arguments whose SIL-COPY guard check succeeds, such as the `(CDR X)` of a checked
recursive call. -/
theorem copy_nested (args : Fin copyFormals.length → Object)
    (checked : guards.external copySymbol args = true) :
    guarded interpretation guards args copyB = some (copyTotal args) :=
  nested_agrees interpretation guards copyCall copy_verified copy_equation args checked

/-! The recursive call's obligation is enforced, and the weak guard is rejected. -/

def improper : Object := .cons (Object.integer 1) (Object.integer 2)

/-- At `(1 . 2)` the ENDP, CAR and CDR guards hold, but the recursive call's guard check
`(TRUE-LISTP (CDR X))` fails, so SIL-COPY's body obligation is false. -/
theorem copy_recursive_obligation :
    listGuard improper = true ∧ guards.external copySymbol (fun _ => improper.cdr) = false ∧
      obligation interpretation guards (fun _ => improper) copyB = false := by
  decide

/-- `(1 . 2)` satisfies `(LISTP X)`, but the recursive call's guard `(LISTP (CDR X))` fails, so
the guard obligations do not hold and guard verification is rejected, as ACL2 rejected
`(verify-guards sil-copy-weak)`. -/
theorem weak_rejected :
    weakG.eval interpretation (fun _ => improper) ≠ Object.nil ∧
      obligation interpretation guards (fun _ => improper) weakB = false ∧
      ¬ Verified interpretation guards weakG weakB ∧
      weakCompliant = false ∧ weakVerifiedAfterAttempt = false := by
  have holds : weakG.eval interpretation (fun _ => improper) ≠ Object.nil := by decide
  have fails : obligation interpretation guards (fun _ => improper) weakB = false := by decide
  refine ⟨holds, fails, fun verified => ?_, rfl, rfl⟩
  have := (verified (fun _ => improper)).2 holds
  rw [fails] at this
  exact Bool.false_ne_true this

/-! ACL2's exported guard clauses, evaluated under the same interpretation. -/

/-- A clause of ACL2's guard conjecture, a disjunction of literals, at one argument list. -/
def clauseHolds (formals : List Name) (env : Fin formals.length → Object) : List Raw → Option Bool
  | [] => some false
  | literal :: rest => do
      let checked ← lower signature formals literal
      return decide (checked.eval interpretation env ≠ Object.nil) || (← clauseHolds formals env rest)

/-- ACL2's one guard clause for SIL-COPY-WEAK is false at `(1 . 2)`, where `weak_rejected` finds
the failed obligation. -/
theorem weak_clause : weakObligations.map (clauseHolds weakFormals (fun _ => improper)) = [some false] := by
  decide

/-- A literal's truth value: `decide (Object.ofBool b ≠ Object.nil)`. -/
abbrev lit (value : Object) : Bool := decide (value ≠ Object.nil)

/-- ACL2's three guard clauses for SIL-COPY hold at every argument. -/
theorem copy_clauses (x : Object) :
    copyObligations.map (clauseHolds copyFormals (fun _ => x)) = [some true, some true, some true] := by
  have shape : copyObligations.map (clauseHolds copyFormals (fun _ => x)) =
      [some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool x.consp) || (lit (x.equal Object.nil) || false))),
        some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool (!x.consp)) || (lit (Object.ofBool x.consp) ||
            (lit (x.equal Object.nil) || false)))),
        some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool (!x.consp)) || (lit (Object.ofBool x.cdr.trueListp) || false)))] := rfl
  rw [shape]
  simp only [lit, decide_ofBool, equal_nil]
  by_cases h : x.trueListp = true
  · rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
    · subst nil; decide
    · subst cons
      simp [Object.consp, Object.cdr, Object.trueListp, rest]
  · simp [h, Object.ofBool]

/-! The source equation again, from the generic lowering soundness theorem. -/

/-- SIL-COPY's interpretation satisfies the pure profile's laws. EQUAL is not declared in its
signature, and the pure profile has no `plus`, so those laws hold vacuously. -/
theorem copyLaws :
    Translated.Recursive.Laws Translated.Recursive.listProfile interpretation oldModel.interpret where
  consp _ _ := rfl
  cdr _ _ := rfl
  car _ _ := rfl
  eq _ _ := rfl
  equal declared _ := absurd declared (by decide)
  endp _ _ := rfl
  plus _ hp _ := by cases hp

theorem member_self {k : Nat} (f : members.Symbol k) : ∃ same : 1 = k, f = same ▸ self := by
  have hk := memberArity f
  subst hk
  refine ⟨rfl, Subtype.ext ?_⟩
  have h := f.property
  change (if f.val = copyName then some 1 else none) = some 1 at h
  split at h
  · assumption
  · cases h

theorem copyMember :
    Translated.Recursive.MemberLaw interpretation (fun state => terminates.interpret state) := by
  intro k f declared values
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  change copyTotal (fun _ => values x0) = terminates.interpret ⟨1, self, values⟩
  have eta : (fun _ => values x0) = values :=
    funext fun i => congrArg values (Fin.ext (only_x0 i).symm)
  rw [eta]
  rfl

/-- SIL-COPY's source equation from `Translated.Recursive.lowerBodyWith_sound`, at the pure
profile, without the per-definition correspondence proof. -/
theorem copy_equation_generic (env : Fin copyFormals.length → Object) :
    copyB.eval interpretation env = copyTotal env := by
  rw [← Translated.Recursive.lowerBodyWith_sound Translated.Recursive.listProfile interpretation
    oldModel.interpret (fun state => terminates.interpret state) copyLaws copyMember env copyB
    copyLowered rfl]
  change _ = terminates.interpret ⟨1, self, env⟩
  rw [terminates.interpret_unfold ⟨1, self, env⟩]
  exact Translated.Recursive.evalWith_irrel Translated.Recursive.listProfile (M := oldModel) env
    (fun state => terminates.interpret state) copyLowered _ _

/-! Guard closure over the admitted activations of a guarded call. -/

/-- SIL-COPY's body obligation, as `copy_verified` computes it. -/
theorem copy_obligation (env : Fin copyFormals.length → Object) :
    obligation interpretation guards env copyB =
      (((true && true) && listGuard (env x0)) &&
        if Object.ofBool (!(env x0).consp) = Object.nil then
          ((((true && true) && listGuard (env x0)) &&
            (((((true && true) && listGuard (env x0)) && true) && (env x0).cdr.trueListp) && true)) &&
              true)
        else true) := rfl

/-- The argument of an activation; SIL-COPY is unary. -/
def argOf (state : Recursive.Call block.members Object) : Object :=
  state.args ⟨0, by have := memberArity state.symbol; omega⟩

/-- An activation is guarded when its argument is a proper list. -/
def activationGuard (state : Recursive.Call block.members Object) : Prop :=
  (argOf state).trueListp = true

/-- One step of guard closure, from the checked guard obligation: on a guarded activation, the
recursive call on the taken branch is guarded. -/
theorem copy_step (state : Recursive.Call block.members Object) (guarded : activationGuard state) :
    (block.body state.symbol).CallsSatisfy oldModel state.args activationGuard := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  change (args 0).trueListp = true at guarded
  have obligations := (copy_verified (fun _ => args 0)).2 (by
    change Object.ofBool (args 0).trueListp ≠ Object.nil
    rw [guarded]; decide)
  rw [copy_obligation] at obligations
  refine ⟨fun consp => ?_, fun _ => trivial⟩
  have hc : (args 0).consp = true := by
    by_contra hn
    exact consp (by change Object.ofBool (args 0).consp = Object.nil; simp [hn, Object.ofBool])
  intro i
  refine Fin.cases trivial (fun j => ?_) i
  refine Fin.cases ?_ (fun j => j.elim0) j
  change ((args 0).cdr).trueListp = true
  change (((true && true) && listGuard (args 0)) &&
    if Object.ofBool (!(args 0).consp) = Object.nil then
      ((((true && true) && listGuard (args 0)) &&
        (((((true && true) && listGuard (args 0)) && true) && (args 0).cdr.trueListp) && true)) && true)
    else true) = true at obligations
  simp only [hc, Bool.not_true] at obligations
  exact (by simpa [Object.ofBool] using obligations : _ ∧ _).2

/-- No chain of SIL-COPY activations is infinite. -/
theorem copy_activations_wf :
    WellFounded (fun next state => block.Activates oldModel state next) :=
  Recursive.Block.activates_wellFounded terminates.wellFounded terminates.decreases

/-- From a guarded initial call, every activation of the admitted recursion is guarded (closure is
proved from `copy_step`, not assumed). At each activation, guarded execution of the body, run once
with its recursive call answered by `copyTotal`, returns the admitted value, which is that
activation's admitted interpretation. No fully recursive guarded execution semantics is defined. -/
theorem copy_activations (args : Fin 1 → Object) (h : (args 0).trueListp = true)
    (state : Recursive.Call block.members Object) (reaches : block.Reaches oldModel ⟨1, self, args⟩ state) :
    (argOf state).trueListp = true ∧
      guarded interpretation guards (fun _ => argOf state) copyB =
        some (copyTotal (fun _ => argOf state)) ∧
      copyTotal (fun _ => argOf state) = terminates.interpret state := by
  have closed : activationGuard state :=
    Recursive.Block.reaches_guarded activationGuard copy_step h reaches
  refine ⟨closed, copy_guarded (fun _ => argOf state) closed, ?_⟩
  obtain ⟨k, f, values⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  have eta : (fun _ => values 0) = values :=
    funext fun i => congrArg values (Fin.ext (only_x0 i).symm)
  change copyTotal (fun _ => values 0) = terminates.interpret ⟨1, self, values⟩
  rw [eta]
  rfl

/-! The weak guard is not closed under its own recursion. -/

def weakMembers : Signature := Signature.empty.add weakName 1

/-- SIL-COPY-WEAK's own lowered body. -/
def weakLowered : Recursive.Body Signature.empty weakMembers 1 :=
  (Translated.Recursive.lowerBody weakMembers weakB).get rfl

def weakSelf : weakMembers.Symbol 1 := ⟨weakName, rfl⟩

/-- The recursive call SIL-COPY-WEAK's body makes at `(1 . 2)`: the call on `2`. -/
def weakChild : Recursive.Call weakMembers Object := ⟨1, weakSelf, fun _ => improper.cdr⟩

/-- `(1 . 2)` satisfies `(LISTP X)`. Its body activates the call on `2`, which does not satisfy
`(LISTP X)`, so the weak guard is not closed under SIL-COPY-WEAK's own recursion. -/
theorem weak_activation_unguarded :
    listGuard improper = true ∧
      weakLowered.Activates oldModel (fun _ => improper) weakChild ∧
      listGuard (weakChild.args ⟨0, by decide⟩) = false := by
  refine ⟨rfl, fun p calls => ?_, rfl⟩
  obtain ⟨onConsp, _⟩ := calls
  let args : Fin 1 → Term Signature.empty 1 := Fin.cases (Term.cdr (Term.var 0)) Fin.elim0
  have activation : p (Recursive.Call.ofTerms oldModel (fun _ => improper) weakSelf args) :=
    onConsp (by decide) 1
  have same : Recursive.Call.ofTerms oldModel (fun _ => improper) weakSelf args = weakChild := by
    simp only [Recursive.Call.ofTerms, weakChild]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  exact same ▸ activation

/-! The one-step premise again, from the generic guard bridge. -/

/-- The source guard table's guard of the member SIL-COPY at an activation is the activation
guard: TRUE-LISTP of its argument. -/
theorem member_guard_iff (state : Recursive.Call block.members Object) :
    Translated.Recursive.MemberGuard guards state ↔ activationGuard state := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  exact ⟨fun ⟨_, g⟩ => g, fun g => ⟨rfl, g⟩⟩

/-- `copy_step` from `Translated.Recursive.lowerBodyWith_guards`: the checked obligation
(`copy_verified`) and the profile laws (`copyLaws`) give the member guard at each activation. -/
theorem copy_step_bridge (state : Recursive.Call block.members Object) (guarded : activationGuard state) :
    (block.body state.symbol).CallsSatisfy oldModel state.args activationGuard := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  change (args 0).trueListp = true at guarded
  have obligations := (copy_verified args).2 (by
    change Object.ofBool (args 0).trueListp ≠ Object.nil
    rw [guarded]; decide)
  have bridge := Translated.Recursive.lowerBodyWith_guards Translated.Recursive.listProfile
    interpretation oldModel.interpret copyLaws guards (scope := copyFormals) args copyB copyLowered rfl
    obligations
  exact bridge.mono fun state g => (member_guard_iff state).1 g

/-- Guard closure over SIL-COPY's activations, with the step from the generic bridge. -/
theorem copy_closed_bridge (args : Fin 1 → Object) (h : (args 0).trueListp = true)
    (state : Recursive.Call block.members Object) (reaches : block.Reaches oldModel ⟨1, self, args⟩ state) :
    activationGuard state :=
  Recursive.Block.reaches_guarded activationGuard copy_step_bridge h reaches

end Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream
