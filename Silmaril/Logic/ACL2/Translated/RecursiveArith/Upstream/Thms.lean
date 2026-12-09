module

public import Silmaril.Logic.ACL2.Translated.RecursiveArith.Defs
public import Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.RecursiveGuards.Thms
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Silmaril.Logic.ACL2.OrdinalAdmission.Defs
public import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
import Silmaril.Logic.ACL2.OrdinalAdmission.Thms
import Silmaril.Logic.ACL2.Recursive.Thms
import Mathlib.Tactic.NormNum
import Silmaril.Logic.ACL2.Translated.Recursive.Thms
public import Silmaril.Logic.ACL2.Recursive.Activation.Thms

@[expose] public section

/-!
ACL2 8.7's SIL-COUNT, counting a proper list, with its verified guard `(TRUE-LISTP X)`:

```
(if (endp x) '0 (binary-+ '1 (sil-count (cdr x))))
```

`RecursiveArith.lowerBody` lowers the checked body with its BINARY-+ context. The existing CDR
certificate checks the decrease of ACL2-COUNT on the recursive branch, and `OrdinalAdmission` gives
the total function `countTotal`. `count_equation` is the source equation, and `countTotal_integer`
shows the admitted count is always an integer, which BINARY-+'s guard needs at the recursive result
(ACL2's fourth guard clause). The guard proof reuses `RecursiveGuards.guarded_agrees`.

Model assumptions:

* the old model interprets `plus` as `Object.binaryAdd` (`plusLaw`);
* ENDP, CDR, CONSP, NOT, EQ, TRUE-LISTP and ACL2-NUMBERP are supplied object functions;
* SIL-COUNT is guarded by its guard and interpreted by `countTotal` (`countCall`).

The two definitions ACL2 rejected are rejected here. SIL-COUNT-STUCK, recursing on X itself,
lowers, but no certificate accepts it. SIL-COUNT-NESTED, with a recursive call in a recursive call's
argument, does not lower.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream

open Standard Guards Source
open Translated.Recursive (conspName carName cdrName endpName eqName)

def trueListpName : Name := ⟨"ACL2", "TRUE-LISTP"⟩
def numberpName : Name := ⟨"ACL2", "ACL2-NUMBERP"⟩
def notName : Name := ⟨"COMMON-LISP", "NOT"⟩
def countName : Name := ⟨"ACL2", "SIL-COUNT"⟩
def stuckName : Name := ⟨"ACL2", "SIL-COUNT-STUCK"⟩
def nestedName : Name := ⟨"ACL2", "SIL-COUNT-NESTED"⟩

def unaryNames : List Name :=
  [endpName, cdrName, conspName, notName, trueListpName, numberpName, countName, stuckName, nestedName]

/-- EQ is binary; the other callees are unary. BINARY-+ is the built-in primitive. -/
def signature : Signature :=
  ⟨fun f => if f = eqName then some 2 else if f ∈ unaryNames then some 1 else none⟩

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

def countB := lowered countFormals countBody rfl
def countG := lowered countFormals countGuard rfl
def stuckB := lowered stuckFormals stuckBody rfl
def nestedB := lowered nestedFormals nestedBody rfl

/-! Admission of SIL-COUNT through the BINARY-+ lowering. -/

def members : Signature := Signature.empty.add countName 1

theorem memberArity {k : Nat} (f : members.Symbol k) : 1 = k := by
  have h := f.property
  change (if f.val = countName then some 1 else none) = some k at h
  split at h <;> simp_all

/-- The existing lowering, over the empty old signature, has no BINARY-+ context: it rejects
SIL-COUNT's body. -/
theorem existing_lowering_rejects : (Translated.Recursive.lowerBody members countB).isNone = true := rfl

def countLowered : Recursive.Body oldSignature members 1 := (lowerBody members countB).get rfl

/-- SIL-COUNT is fresh over the old signature, which declares only BINARY-+. -/
theorem fresh {name : Name} {k : Nat} (h : members.arity name = some k) : oldSignature.arity name = none := by
  change (if name = countName then some 1 else none) = some k at h
  split at h
  · rename_i same
    subst same
    rfl
  · cases h

def block : Recursive.Block oldSignature where
  members := members
  fresh := fresh
  body f := memberArity f ▸ countLowered

def self : block.members.Symbol 1 := ⟨countName, rfl⟩

def certificate : Recursive.Certificate := .ite (.apply [.base, .cdr 0]) .base

def blockCertificate : Recursive.BlockCertificate block := fun _ => certificate

def measureArgument : Recursive.MeasureArgument block.members :=
  fun f => (0 : Fin 1).cast (memberArity f)

theorem accepted : blockCertificate.Accepted block measureArgument := by
  intro k f
  have hk : 1 = k := memberArity f
  subst k
  rfl

/-- The old model: ACL2 objects, with `plus` interpreted as BINARY-+. -/
def oldModel : Model oldSignature where
  primitives := objectPrimitives
  interpret {n} _ args :=
    if h : n = 2 then (args ((0 : Fin 2).cast h.symm)).binaryAdd (args ((1 : Fin 2).cast h.symm))
    else Object.nil

theorem plus_law : plusLaw oldModel Object.binaryAdd := fun _ => rfl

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

/-- The admitted total SIL-COUNT. -/
def countTotal (args : Fin 1 → Object) : Object :=
  terminates.model.interpret (block.symbol self) args

/-! The supplied callees and guards. -/

def unary (x : Object) (name : Name) : Object :=
  if name = endpName then Object.ofBool (!x.consp)
  else if name = cdrName then x.cdr
  else if name = conspName then Object.ofBool x.consp
  else if name = notName then Object.ofBool (decide (x = Object.nil))
  else if name = trueListpName then Object.ofBool x.trueListp
  else if name = numberpName then Object.ofBool x.numberp
  else if name = countName ∨ name = stuckName ∨ name = nestedName then countTotal (fun _ => x)
  else Object.nil

def interpretation : Interpretation signature := fun {n} f args =>
  if h : n = 1 then unary (args ((0 : Fin 1).cast h.symm)) f.val
  else if h : n = 2 then (args ((0 : Fin 2).cast h.symm)).equal (args ((1 : Fin 2).cast h.symm))
  else Object.nil

def listGuard (x : Object) : Bool := x.consp || decide (x = Object.nil)

def guards : GuardTable signature where
  primitive
    | .binaryAdd, args => (args 0).numberp && (args 1).numberp
    | _, _ => true
  external {n} f args :=
    if h : n = 1 then
      let x := args ((0 : Fin 1).cast h.symm)
      if f.val = endpName ∨ f.val = cdrName then listGuard x
      else if f.val = countName then x.trueListp
      else true
    else true

theorem ofBool_ne_nil (b : Bool) : Object.ofBool b ≠ Object.nil ↔ b = true := by
  cases b <;> decide

theorem decide_ofBool (b : Bool) : decide (Object.ofBool b ≠ Object.nil) = b := by
  cases b <;> decide

/-- The supplied BINARY-+ guard is ACL2's exported guard, read with the supplied ACL2-NUMBERP. -/
theorem binaryAdd_guard (x y : Object) :
    guards.primitive .binaryAdd (fun i => if i.val = 0 then x else y) = true ↔
      (lowered binaryAddGuardFormals binaryAddGuard rfl).eval interpretation
        (fun i => if i.val = 0 then x else y) ≠ Object.nil := by
  change (x.numberp && y.numberp) = true ↔
    (if Object.ofBool x.numberp = Object.nil then Object.nil else Object.ofBool y.numberp) ≠ Object.nil
  cases x.numberp <;> cases y.numberp <;> decide

/-! SIL-COUNT: its source equation, integer results, verified guards and agreement. -/

def x0 : Fin countFormals.length := ⟨0, by decide⟩

theorem only_x0 (i : Fin 1) : (i : Nat) = 0 := Nat.lt_one_iff.mp i.isLt

def countSymbol : signature.Symbol countFormals.length := ⟨countName, rfl⟩

theorem countCall : RecursiveGuards.SelfCall interpretation guards countG countSymbol countTotal where
  guarded args := by
    change (args x0).trueListp = decide (Object.ofBool (args x0).trueListp ≠ Object.nil)
    rw [decide_ofBool]
  admitted args := by
    change countTotal (fun _ => args x0) = countTotal args
    exact congrArg countTotal (funext fun i => congrArg args (Fin.ext (only_x0 i).symm))

/-- The checked body, with the self-call answered by `countTotal`, is the admitted body term. -/
theorem correspondence (env : Fin countFormals.length → Object) :
    countB.eval interpretation env = ((block.body self).toTerm block).eval terminates.model env := by
  change (if Object.ofBool (!(env x0).consp) = Object.nil then
      (Object.integer 1).binaryAdd (countTotal (fun _ => (env x0).cdr))
    else Object.integer 0) =
    (if Object.ofBool (env x0).consp = Object.nil then Object.integer 0
    else (Object.integer 1).binaryAdd (terminates.model.interpret (block.symbol self) _))
  cases (env x0).consp with
  | false => rfl
  | true =>
    change (Object.integer 1).binaryAdd (countTotal (fun _ => (env x0).cdr)) =
      (Object.integer 1).binaryAdd (terminates.model.interpret (block.symbol self) _)
    refine congrArg (fun args : Fin 1 → Object =>
      (Object.integer 1).binaryAdd (terminates.model.interpret (block.symbol self) args)) ?_
    exact funext fun j => Fin.cases rfl (fun k => k.elim0) j

/-- The admitted SIL-COUNT satisfies the exported body for every input. -/
theorem count_equation (env : Fin countFormals.length → Object) :
    countB.eval interpretation env = countTotal env :=
  (correspondence env).trans
    ((Sentence.holds_eq terminates.model _ _).1 (terminates.equation_holds self) env).symm

theorem add_integers (a b : Int) :
    (Object.integer a).binaryAdd (.integer b) = .integer (a + b) := by
  simp only [Object.binaryAdd, Object.integer, Object.real, Object.imag, Object.ofParts]
  norm_num

/-- The admitted count returns an integer on every object, the fact BINARY-+'s guard needs at the
recursive result. -/
theorem countTotal_integer (x : Object) : ∃ k : Int, countTotal (fun _ => x) = .integer k := by
  induction x with
  | cons head tail _ ih =>
    obtain ⟨k, hk⟩ := ih
    have unfold : (Object.integer 1).binaryAdd (countTotal (fun _ => tail)) =
        countTotal (fun _ => .cons head tail) := count_equation (fun _ => .cons head tail)
    exact ⟨1 + k, by rw [← unfold, hk, add_integers]⟩
  | _ => exact ⟨0, (count_equation _).symm⟩

theorem trueListp_cases {x : Object} (h : x.trueListp = true) :
    x = Object.nil ∨ ∃ head tail, x = .cons head tail ∧ tail.trueListp = true := by
  cases x with
  | cons head tail => exact .inr ⟨head, tail, rfl, h⟩
  | _ => exact .inl (of_decide_eq_true h)

theorem integer_numberp (k : Int) : (Object.integer k).numberp = true := rfl

/-- ACL2's guard clauses for SIL-COUNT, checked along both branches: the ENDP guard, then on the
CONSP branch the CDR guard, the recursive call's guard `(TRUE-LISTP (CDR X))`, and BINARY-+'s guard,
which needs the recursive result to be a number (`countTotal_integer`). -/
theorem count_verified : Verified interpretation guards countG countB := by
  intro env
  have body : obligation interpretation guards env countB =
      (((true && true) && listGuard (env x0)) &&
        if Object.ofBool (!(env x0).consp) = Object.nil then
          ((true && (((((true && true) && listGuard (env x0)) && true) && (env x0).cdr.trueListp) &&
              true)) &&
            ((Object.integer 1).numberp && (countTotal (fun _ => (env x0).cdr)).numberp))
        else true) := rfl
  have guard : countG.eval interpretation env = Object.ofBool (env x0).trueListp := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  rw [body]
  rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
  · rw [nil]; rfl
  · rw [cons]
    obtain ⟨k, hk⟩ := countTotal_integer tail
    simp [listGuard, Object.consp, Object.cdr, Object.ofBool, rest, hk, integer_numberp]

/-- Guarded execution of SIL-COUNT's body from a proper list succeeds with the admitted total
value. The body runs once; its recursive call is checked against `(TRUE-LISTP (CDR X))` and
answered by `countTotal`. -/
theorem count_guarded (env : Fin countFormals.length → Object) (h : (env x0).trueListp = true) :
    guarded interpretation guards env countB = some (countTotal env) :=
  RecursiveGuards.guarded_agrees interpretation guards count_verified count_equation env
    (by change Object.ofBool (env x0).trueListp ≠ Object.nil; rw [h]; decide)

/-- The same at any arguments whose SIL-COUNT guard check succeeds. -/
theorem count_nested (args : Fin countFormals.length → Object)
    (checked : guards.external countSymbol args = true) :
    guarded interpretation guards args countB = some (countTotal args) :=
  RecursiveGuards.nested_agrees interpretation guards countCall count_verified count_equation args
    checked

/-! ACL2's exported guard clauses, evaluated under the same interpretation. -/

def clauseHolds (formals : List Name) (env : Fin formals.length → Object) : List Raw → Option Bool
  | [] => some false
  | literal :: rest => do
      let checked ← lower signature formals literal
      return decide (checked.eval interpretation env ≠ Object.nil) || (← clauseHolds formals env rest)

abbrev lit (value : Object) : Bool := decide (value ≠ Object.nil)

theorem equal_nil (x : Object) : x.equal Object.nil = Object.ofBool (decide (x = Object.nil)) := rfl

/-- ACL2's four guard clauses for SIL-COUNT, including `(ACL2-NUMBERP (SIL-COUNT (CDR X)))`, hold at
every argument. -/
theorem count_clauses (x : Object) :
    countObligations.map (clauseHolds countFormals (fun _ => x)) =
      [some true, some true, some true, some true] := by
  have shape : countObligations.map (clauseHolds countFormals (fun _ => x)) =
      [some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool x.consp) || (lit (x.equal Object.nil) || false))),
        some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool (!x.consp)) || (lit (Object.ofBool x.consp) ||
            (lit (x.equal Object.nil) || false)))),
        some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool (!x.consp)) || (lit (Object.ofBool x.cdr.trueListp) || false))),
        some (lit (Object.ofBool (decide (Object.ofBool x.trueListp = Object.nil))) ||
          (lit (Object.ofBool (!x.consp)) ||
            (lit (Object.ofBool (countTotal (fun _ => x.cdr)).numberp) || false)))] := rfl
  rw [shape]
  obtain ⟨k, hk⟩ := countTotal_integer x.cdr
  simp only [lit, decide_ofBool, equal_nil, hk, integer_numberp]
  by_cases h : x.trueListp = true
  · rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
    · subst nil; decide
    · subst cons
      simp [Object.consp, Object.cdr, Object.trueListp, rest]
  · simp [h, Object.ofBool]

/-! The two definitions ACL2 rejected. -/

def stuckMembers : Signature := Signature.empty.add stuckName 1
def nestedMembers : Signature := Signature.empty.add nestedName 1

/-- SIL-COUNT-STUCK lowers through the BINARY-+ context. -/
def stuckLowered : Recursive.Body oldSignature stuckMembers 1 := (lowerBody stuckMembers stuckB).get rfl

def stuckSelf : stuckMembers.Symbol 1 := ⟨stuckName, rfl⟩

/-- Its recursive call passes X itself, which no CDR fact covers. -/
theorem stuck_call_rejected (caller : Fin 1) (path : Recursive.Path oldSignature 1)
    (arg : Recursive.MeasureArgument stuckMembers) (cert : Recursive.Certificate) :
    cert.check arg caller path (.call stuckSelf (Fin.cases (.var 0) Fin.elim0)) = false := by
  cases cert with
  | cdr guard =>
    simp only [Recursive.Certificate.check]
    cases path[guard]? with
    | none => rfl
    | some fact =>
      have : (Fin.cases (.var 0) Fin.elim0 : Fin 1 → Term oldSignature 1) (arg stuckSelf) = .var 0 :=
        by rw [show arg stuckSelf = 0 from Fin.ext (only_x0 _)]; rfl
      simp only [Option.any_some, this, Recursive.checkCdr]
  | _ => rfl

/-- No termination certificate accepts SIL-COUNT-STUCK: ACL2-COUNT of X does not decrease, and ACL2
found no measure. -/
theorem stuck_rejected (arg : Recursive.MeasureArgument stuckMembers) (cert : Recursive.Certificate) :
    cert.check arg (arg stuckSelf) [] stuckLowered = false ∧ stuckAdmitted = false := by
  refine ⟨?_, rfl⟩
  cases cert with
  | ite yes no =>
    cases yes with
    | apply certs =>
      change ((certs.length == 2 && (List.finRange 2).all fun i =>
          (certs[i.val]?).any (Recursive.Certificate.check arg (arg stuckSelf) _ _)) && _) = false
      match certs with
      | [] => rfl
      | [_] => rfl
      | [first, second] =>
        have call := stuck_call_rejected (arg stuckSelf) ((.consp (.var 0), true) :: []) arg second
        simp only [List.finRange]
        simp
        exact fun _ checked => absurd checked (Bool.eq_false_iff.mp call)
      | _ :: _ :: _ :: _ => simp
    | _ => rfl
  | _ => rfl

/-- SIL-COUNT-NESTED does not lower: the recursive call's argument contains a recursive call,
which is not an old term. ACL2 could not prove its measure conjecture. -/
theorem nested_rejected :
    (lowerBody nestedMembers nestedB).isNone = true ∧ nestedAdmitted = false :=
  ⟨rfl, rfl⟩

/-! The source equation again, from the generic lowering soundness theorem. -/

/-- SIL-COUNT's interpretation satisfies the profile laws. CAR and EQUAL are not declared in its
signature, so their laws hold vacuously. -/
theorem countLaws : Translated.Recursive.Laws arithProfile interpretation oldModel.interpret where
  consp _ _ := rfl
  cdr _ _ := rfl
  car declared _ := absurd declared (by decide)
  eq _ _ := rfl
  equal declared _ := absurd declared (by decide)
  endp _ _ := rfl
  plus _ hp _ := by cases hp; rfl

theorem member_self {k : Nat} (f : members.Symbol k) : ∃ same : 1 = k, f = same ▸ self := by
  have hk := memberArity f
  subst hk
  refine ⟨rfl, Subtype.ext ?_⟩
  have h := f.property
  change (if f.val = countName then some 1 else none) = some 1 at h
  split at h
  · assumption
  · cases h

/-- The member law, with the admitted interpretation as the member semantics. -/
theorem countMember :
    Translated.Recursive.MemberLaw interpretation (fun state => terminates.interpret state) := by
  intro k f declared values
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  change countTotal (fun _ => values x0) = terminates.interpret ⟨1, self, values⟩
  have eta : (fun _ => values x0) = values :=
    funext fun i => congrArg values (Fin.ext (only_x0 i).symm)
  rw [eta]
  rfl

/-- SIL-COUNT's source equation from `Translated.Recursive.lowerBodyWith_sound`: no per-definition
correspondence proof is used, only the profile laws, the member law and admission's unfolding. -/
theorem count_equation_generic (env : Fin countFormals.length → Object) :
    countB.eval interpretation env = countTotal env := by
  rw [← Translated.Recursive.lowerBodyWith_sound arithProfile interpretation oldModel.interpret
    (fun state => terminates.interpret state) countLaws countMember env countB countLowered rfl]
  change _ = terminates.interpret ⟨1, self, env⟩
  rw [terminates.interpret_unfold ⟨1, self, env⟩]
  exact Translated.Recursive.evalWith_irrel arithProfile (M := oldModel) env
    (fun state => terminates.interpret state) countLowered _ _

/-! Guard closure over SIL-COUNT's activations, from the generic guard bridge. The recursive call
sits in a BINARY-+ context, so the bridge's context case is exercised. -/

/-- The argument of an activation; SIL-COUNT is unary. -/
def argOf (state : Recursive.Call block.members Object) : Object :=
  state.args ⟨0, by have := memberArity state.symbol; omega⟩

/-- An activation is guarded when its argument is a proper list. -/
def activationGuard (state : Recursive.Call block.members Object) : Prop :=
  (argOf state).trueListp = true

/-- The source guard table's guard of the member SIL-COUNT at an activation is the activation
guard. -/
theorem member_guard_iff (state : Recursive.Call block.members Object) :
    Translated.Recursive.MemberGuard guards state ↔ activationGuard state := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  exact ⟨fun ⟨_, g⟩ => g, fun g => ⟨rfl, g⟩⟩

/-- One step of guard closure, from `Translated.Recursive.lowerBodyWith_guards`, the checked
obligation (`count_verified`) and the profile laws (`countLaws`). -/
theorem count_step_bridge (state : Recursive.Call block.members Object)
    (guarded : activationGuard state) :
    (block.body state.symbol).CallsSatisfy oldModel state.args activationGuard := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  change (args 0).trueListp = true at guarded
  have obligations := (count_verified args).2 (by
    change Object.ofBool (args 0).trueListp ≠ Object.nil
    rw [guarded]; decide)
  have bridge := Translated.Recursive.lowerBodyWith_guards arithProfile interpretation
    oldModel.interpret countLaws guards (scope := countFormals) args countB countLowered rfl
    obligations
  exact bridge.mono fun state g => (member_guard_iff state).1 g

/-- No chain of SIL-COUNT activations is infinite. -/
theorem count_activations_wf :
    WellFounded (fun next state => block.Activates oldModel state next) :=
  Recursive.Block.activates_wellFounded terminates.wellFounded terminates.decreases

/-- From a guarded initial call, every activation of the admitted recursion is guarded (closure is
proved from `count_step_bridge`, not assumed). At each activation, guarded execution of the body,
run once with its recursive call answered by `countTotal`, returns the admitted value, which is that
activation's admitted interpretation. No fully recursive guarded execution semantics is defined. -/
theorem count_activations (args : Fin 1 → Object) (h : (args 0).trueListp = true)
    (state : Recursive.Call block.members Object)
    (reaches : block.Reaches oldModel ⟨1, self, args⟩ state) :
    (argOf state).trueListp = true ∧
      guarded interpretation guards (fun _ => argOf state) countB =
        some (countTotal (fun _ => argOf state)) ∧
      countTotal (fun _ => argOf state) = terminates.interpret state := by
  have closed : activationGuard state :=
    Recursive.Block.reaches_guarded activationGuard count_step_bridge h reaches
  refine ⟨closed, count_guarded (fun _ => argOf state) closed, ?_⟩
  obtain ⟨k, f, values⟩ := state
  obtain ⟨same, rfl⟩ := member_self f
  subst same
  have eta : (fun _ => values 0) = values :=
    funext fun i => congrArg values (Fin.ext (only_x0 i).symm)
  change countTotal (fun _ => values 0) = terminates.interpret ⟨1, self, values⟩
  rw [eta]
  rfl

end Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream
