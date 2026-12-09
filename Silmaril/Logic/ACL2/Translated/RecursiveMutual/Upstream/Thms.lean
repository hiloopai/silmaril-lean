module

public import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.Recursive.Defs
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Silmaril.Logic.ACL2.OrdinalAdmission.Defs
public import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
public import Silmaril.Logic.ACL2.Recursive.Activation.Thms
public import Silmaril.Logic.ACL2.Translated.Guards.Defs
import Silmaril.Logic.ACL2.OrdinalAdmission.Thms
import Silmaril.Logic.ACL2.Recursive.Thms
import Silmaril.Logic.ACL2.Translated.Recursive.Thms
import Silmaril.Logic.ACL2.Translated.Guards.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveGuards.Thms

@[expose] public section

/-!
ACL2 8.7's mutually recursive SIL-EVENS and SIL-ODDS, each guarded by `(TRUE-LISTP X)`:

```
(sil-evens x) = (if (endp x) 'nil (cons (car x) (sil-odds (cdr x))))
(sil-odds x)  = (if (endp x) 'nil (sil-evens (cdr x)))
```

Both bodies are lowered by the shared list-profile lowering into one two-member block. Per-member
CDR certificates and `OrdinalAdmission` admit the block, and the generic theorems give both members'
source equations (`lowerBodyWith_sound`) and guard closure across members (`lowerBodyWith_guards`,
`reaches_guarded`).

Model assumptions: ENDP, CAR, CDR, CONSP, NOT, EQ, LISTP and TRUE-LISTP are supplied object
functions. The guards of ENDP, CAR and CDR are this fixture's exported guards (`guard_table`), and
TRUE-LISTP and LISTP satisfy its exported bodies (`callee_bodies`). SIL-EVENS and SIL-ODDS are guarded by their guard and interpreted by the admitted block.
The stuck names are declared only so that the edited clique lowers; they are given no semantics.

The negative sample is an edited clique whose SIL-ODDS-STUCK calls SIL-EVENS-STUCK on X itself.
The Lean result (`stuck_rejected`) concerns this repository's certificate checker: no certificate
accepts that body. ACL2's result is the pinned export: ACL2 8.7 found no measure and admitted neither
function. The two are recorded separately; neither is derived from the other.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

open Standard Guards Source
open Translated.Recursive (conspName carName cdrName endpName eqName)

def trueListpName : Name := ⟨"ACL2", "TRUE-LISTP"⟩
def listpName : Name := ⟨"COMMON-LISP", "LISTP"⟩
def notName : Name := ⟨"COMMON-LISP", "NOT"⟩
def evensName : Name := ⟨"ACL2", "SIL-EVENS"⟩
def oddsName : Name := ⟨"ACL2", "SIL-ODDS"⟩
def evensStuckName : Name := ⟨"ACL2", "SIL-EVENS-STUCK"⟩
def oddsStuckName : Name := ⟨"ACL2", "SIL-ODDS-STUCK"⟩

def unaryNames : List Name :=
  [endpName, carName, cdrName, conspName, notName, listpName, trueListpName, evensName, oddsName,
    evensStuckName, oddsStuckName]

/-- EQ is binary; the other callees are unary. CONS is the built-in primitive. -/
def signature : Signature :=
  ⟨fun f => if f = eqName then some 2 else if f ∈ unaryNames then some 1 else none⟩

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

def evensB := lowered evensFormals evensBody rfl
def evensG := lowered evensFormals evensGuard rfl
def oddsB := lowered oddsFormals oddsBody rfl
def oddsG := lowered oddsFormals oddsGuard rfl

/-! The two-member block. -/

def members : Signature := (Signature.empty.add evensName 1).add oddsName 1

theorem member_cases {k : Nat} (f : members.Symbol k) :
    1 = k ∧ (f.val = evensName ∨ f.val = oddsName) := by
  have h := f.property
  change (if f.val = oddsName then some 1 else if f.val = evensName then some 1 else none) = some k at h
  split at h
  · exact ⟨Option.some.inj h, .inr ‹_›⟩
  · split at h
    · exact ⟨Option.some.inj h, .inl ‹_›⟩
    · cases h

theorem memberArity {k : Nat} (f : members.Symbol k) : 1 = k := (member_cases f).1

def evensLowered : Recursive.Body Signature.empty members 1 :=
  (Translated.Recursive.lowerBody members evensB).get rfl
def oddsLowered : Recursive.Body Signature.empty members 1 :=
  (Translated.Recursive.lowerBody members oddsB).get rfl

def block : Recursive.Block Signature.empty where
  members := members
  fresh _ := rfl
  body f := memberArity f ▸ (if f.val = evensName then evensLowered else oddsLowered)

def evensSelf : block.members.Symbol 1 := ⟨evensName, rfl⟩
def oddsSelf : block.members.Symbol 1 := ⟨oddsName, rfl⟩

/-- Every member is SIL-EVENS or SIL-ODDS, at arity one. -/
theorem member_self {k : Nat} (f : members.Symbol k) :
    ∃ same : 1 = k, f = same ▸ evensSelf ∨ f = same ▸ oddsSelf := by
  obtain ⟨same, which⟩ := member_cases f
  subst same
  exact ⟨rfl, which.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩

def evensCert : Recursive.Certificate := .ite (.apply [.base, .cdr 0]) .base
def oddsCert : Recursive.Certificate := .ite (.cdr 0) .base

def blockCertificate : Recursive.BlockCertificate block := fun f =>
  if f.val = evensName then evensCert else oddsCert

def measureArgument : Recursive.MeasureArgument block.members :=
  fun f => (0 : Fin 1).cast (memberArity f)

theorem accepted : blockCertificate.Accepted block measureArgument := by
  intro k f
  obtain ⟨same, which⟩ := member_self f
  subst same
  rcases which with rfl | rfl <;> rfl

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

/-- The admitted SIL-EVENS and SIL-ODDS. -/
def evensTotal (args : Fin 1 → Object) : Object := terminates.interpret ⟨1, evensSelf, args⟩
def oddsTotal (args : Fin 1 → Object) : Object := terminates.interpret ⟨1, oddsSelf, args⟩

/-! The supplied callees, guards and laws. -/

def unary (x : Object) (name : Name) : Object :=
  if name = endpName then Object.ofBool (!x.consp)
  else if name = carName then x.car
  else if name = cdrName then x.cdr
  else if name = conspName then Object.ofBool x.consp
  else if name = notName then Object.ofBool (decide (x = Object.nil))
  else if name = listpName then Object.ofBool (x.consp || decide (x = Object.nil))
  else if name = trueListpName then Object.ofBool x.trueListp
  else if name = evensName then evensTotal (fun _ => x)
  else if name = oddsName then oddsTotal (fun _ => x)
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
      if f.val = endpName ∨ f.val = carName ∨ f.val = cdrName then listGuard x
      else if f.val = evensName ∨ f.val = oddsName then x.trueListp
      else true
    else true

theorem ofBool_ne_nil (b : Bool) : Object.ofBool b ≠ Object.nil ↔ b = true := by
  cases b <;> decide

theorem equal_nil (x : Object) : x.equal Object.nil = Object.ofBool (decide (x = Object.nil)) := rfl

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

/-- The supplied guards of ENDP, CAR and CDR are ACL2's guards from this fixture's export, lowered
and evaluated under the same interpretation. -/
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

/-- The supplied TRUE-LISTP, the members' guard, and LISTP satisfy the exported logical bodies. -/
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

theorem laws :
    Translated.Recursive.Laws Translated.Recursive.listProfile interpretation oldModel.interpret where
  consp _ _ := rfl
  cdr _ _ := rfl
  car _ _ := rfl
  eq _ _ := rfl
  equal declared _ := absurd declared (by decide)
  endp _ _ := rfl
  plus _ hp _ := by cases hp

def x0 : Fin evensFormals.length := ⟨0, by decide⟩

theorem only_x0 (i : Fin 1) : (i : Nat) = 0 := Nat.lt_one_iff.mp i.isLt

theorem eta (values : Fin 1 → Object) : (fun _ => values x0) = values :=
  funext fun i => congrArg values (Fin.ext (only_x0 i).symm)

/-- The member law: the checked source interprets both members by the admitted block. -/
theorem memberLaw :
    Translated.Recursive.MemberLaw interpretation (fun state => terminates.interpret state) := by
  intro k f declared values
  obtain ⟨same, which⟩ := member_self f
  subst same
  rcases which with rfl | rfl
  · change evensTotal (fun _ => values x0) = terminates.interpret ⟨1, evensSelf, values⟩
    rw [eta]; rfl
  · change oddsTotal (fun _ => values x0) = terminates.interpret ⟨1, oddsSelf, values⟩
    rw [eta]; rfl

/-! Both source equations, from `Translated.Recursive.lowerBodyWith_sound`. -/

theorem evens_equation (env : Fin evensFormals.length → Object) :
    evensB.eval interpretation env = evensTotal env := by
  rw [← Translated.Recursive.lowerBodyWith_sound Translated.Recursive.listProfile interpretation
    oldModel.interpret (fun state => terminates.interpret state) laws memberLaw env evensB
    evensLowered rfl]
  change _ = terminates.interpret ⟨1, evensSelf, env⟩
  rw [terminates.interpret_unfold ⟨1, evensSelf, env⟩]
  exact Translated.Recursive.evalWith_irrel Translated.Recursive.listProfile (M := oldModel) env
    (fun state => terminates.interpret state) evensLowered _ _

theorem odds_equation (env : Fin oddsFormals.length → Object) :
    oddsB.eval interpretation env = oddsTotal env := by
  rw [← Translated.Recursive.lowerBodyWith_sound Translated.Recursive.listProfile interpretation
    oldModel.interpret (fun state => terminates.interpret state) laws memberLaw env oddsB
    oddsLowered rfl]
  change _ = terminates.interpret ⟨1, oddsSelf, env⟩
  rw [terminates.interpret_unfold ⟨1, oddsSelf, env⟩]
  exact Translated.Recursive.evalWith_irrel Translated.Recursive.listProfile (M := oldModel) env
    (fun state => terminates.interpret state) oddsLowered _ _

/-! Both guard obligations. -/

theorem trueListp_cases {x : Object} (h : x.trueListp = true) :
    x = Object.nil ∨ ∃ head tail, x = .cons head tail ∧ tail.trueListp = true := by
  cases x with
  | cons head tail => exact .inr ⟨head, tail, rfl, h⟩
  | _ => exact .inl (of_decide_eq_true h)

theorem evens_obligation (env : Fin evensFormals.length → Object) :
    obligation interpretation guards env evensB =
      (((true && true) && listGuard (env x0)) &&
        if Object.ofBool (!(env x0).consp) = Object.nil then
          ((((true && true) && listGuard (env x0)) &&
            (((((true && true) && listGuard (env x0)) && true) && (env x0).cdr.trueListp) && true)) &&
              true)
        else true) := rfl

theorem odds_obligation (env : Fin oddsFormals.length → Object) :
    obligation interpretation guards env oddsB =
      (((true && true) && listGuard (env x0)) &&
        if Object.ofBool (!(env x0).consp) = Object.nil then
          ((((true && true) && listGuard (env x0)) && true) && (env x0).cdr.trueListp)
        else true) := rfl

theorem evens_verified : Verified interpretation guards evensG evensB := by
  intro env
  refine ⟨rfl, fun h => ?_⟩
  change Object.ofBool (env x0).trueListp ≠ Object.nil at h
  rw [ofBool_ne_nil] at h
  rw [evens_obligation]
  rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
  · rw [nil]; rfl
  · rw [cons]; simp [listGuard, Object.consp, Object.cdr, Object.ofBool, rest]

theorem odds_verified : Verified interpretation guards oddsG oddsB := by
  intro env
  refine ⟨rfl, fun h => ?_⟩
  change Object.ofBool (env x0).trueListp ≠ Object.nil at h
  rw [ofBool_ne_nil] at h
  rw [odds_obligation]
  rcases trueListp_cases h with nil | ⟨head, tail, cons, rest⟩
  · rw [nil]; rfl
  · rw [cons]; simp [listGuard, Object.consp, Object.cdr, Object.ofBool, rest]

/-! Guarded execution of each body agrees with the admitted value. -/

theorem evens_guarded (env : Fin evensFormals.length → Object) (h : (env x0).trueListp = true) :
    guarded interpretation guards env evensB = some (evensTotal env) :=
  RecursiveGuards.guarded_agrees interpretation guards evens_verified evens_equation env
    (by change Object.ofBool (env x0).trueListp ≠ Object.nil; rw [h]; decide)

theorem odds_guarded (env : Fin oddsFormals.length → Object) (h : (env x0).trueListp = true) :
    guarded interpretation guards env oddsB = some (oddsTotal env) :=
  RecursiveGuards.guarded_agrees interpretation guards odds_verified odds_equation env
    (by change Object.ofBool (env x0).trueListp ≠ Object.nil; rw [h]; decide)

/-! Guard closure across both members, from the generic guard bridge. -/

/-- The argument of an activation; both members are unary. -/
def argOf (state : Recursive.Call block.members Object) : Object :=
  state.args ⟨0, by have := memberArity state.symbol; omega⟩

def activationGuard (state : Recursive.Call block.members Object) : Prop :=
  (argOf state).trueListp = true

/-- The source guard table's guard of either member at an activation is the activation guard. -/
theorem member_guard_iff (state : Recursive.Call block.members Object) :
    Translated.Recursive.MemberGuard guards state ↔ activationGuard state := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, which⟩ := member_self f
  subst same
  rcases which with rfl | rfl <;> exact ⟨fun ⟨_, g⟩ => g, fun g => ⟨rfl, g⟩⟩

/-- One step for both members: each body's checked obligation (`evens_verified`, `odds_verified`)
and the bridge give the guard at every activation, including the other member's. -/
theorem mutual_step (state : Recursive.Call block.members Object) (guarded : activationGuard state) :
    (block.body state.symbol).CallsSatisfy oldModel state.args activationGuard := by
  obtain ⟨k, f, args⟩ := state
  obtain ⟨same, which⟩ := member_self f
  subst same
  change (args 0).trueListp = true at guarded
  have holds : Object.ofBool (args 0).trueListp ≠ Object.nil := by rw [guarded]; decide
  rcases which with rfl | rfl
  · have bridge := Translated.Recursive.lowerBodyWith_guards Translated.Recursive.listProfile
      interpretation oldModel.interpret laws guards (scope := evensFormals) args evensB evensLowered rfl
      ((evens_verified args).2 holds)
    exact bridge.mono fun state g => (member_guard_iff state).1 g
  · have bridge := Translated.Recursive.lowerBodyWith_guards Translated.Recursive.listProfile
      interpretation oldModel.interpret laws guards (scope := oddsFormals) args oddsB oddsLowered rfl
      ((odds_verified args).2 holds)
    exact bridge.mono fun state g => (member_guard_iff state).1 g

theorem mutual_activations_wf :
    WellFounded (fun next state => block.Activates oldModel state next) :=
  Recursive.Block.activates_wellFounded terminates.wellFounded terminates.decreases

/-- From a guarded call of either member, every activation of the admitted mutual recursion, of
either member, is guarded (closure proved from `mutual_step`, not assumed). At each activation,
guarded execution of that member's body, run once, returns the admitted value of the activation.
No fully recursive guarded execution semantics is defined. -/
theorem mutual_activations (start : Recursive.Call block.members Object) (h : activationGuard start)
    (state : Recursive.Call block.members Object) (reaches : block.Reaches oldModel start state) :
    activationGuard state ∧
      (state.symbol.val = evensName →
        guarded interpretation guards (fun _ => argOf state) evensB =
          some (terminates.interpret state)) ∧
      (state.symbol.val = oddsName →
        guarded interpretation guards (fun _ => argOf state) oddsB =
          some (terminates.interpret state)) := by
  have closed : activationGuard state := Recursive.Block.reaches_guarded activationGuard mutual_step h reaches
  obtain ⟨k, f, values⟩ := state
  obtain ⟨same, which⟩ := member_self f
  subst same
  change (values x0).trueListp = true at closed
  rcases which with rfl | rfl
  · refine ⟨closed, fun _ => ?_, fun other => ((show evensName ≠ oddsName by decide) other).elim⟩
    exact (evens_guarded (fun _ => values x0) closed).trans (congrArg some (congrArg evensTotal (eta values)))
  · refine ⟨closed, fun other => ((show oddsName ≠ evensName by decide) other).elim, fun _ => ?_⟩
    exact (odds_guarded (fun _ => values x0) closed).trans (congrArg some (congrArg oddsTotal (eta values)))

/-- A cross-member activation: SIL-EVENS on `(1 2)` activates SIL-ODDS on `(2)`. -/
theorem evens_activates_odds :
    block.Activates oldModel
      ⟨1, evensSelf, fun _ => .cons (Object.integer 1) (.cons (Object.integer 2) Object.nil)⟩
      ⟨1, oddsSelf, fun _ => .cons (Object.integer 2) Object.nil⟩ := by
  intro p calls
  obtain ⟨onConsp, _⟩ := calls
  let args : Fin 1 → Term Signature.empty 1 := Fin.cases (Term.cdr (Term.var 0)) Fin.elim0
  have activation : p (Recursive.Call.ofTerms oldModel
      (fun _ => .cons (Object.integer 1) (.cons (Object.integer 2) Object.nil)) oddsSelf args) :=
    onConsp (by decide) 1
  have same : Recursive.Call.ofTerms oldModel
      (fun _ => .cons (Object.integer 1) (.cons (Object.integer 2) Object.nil)) oddsSelf args =
      ⟨1, oddsSelf, fun _ => .cons (Object.integer 2) Object.nil⟩ := by
    simp only [Recursive.Call.ofTerms]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  exact same ▸ activation

/-! The edited clique ACL2 rejected. -/

def stuckMembers : Signature := (Signature.empty.add evensStuckName 1).add oddsStuckName 1

def evensStuckB := lowered evensStuckFormals evensStuckBody rfl
def oddsStuckB := lowered oddsStuckFormals oddsStuckBody rfl

/-- Both edited bodies lower through the shared lowering. -/
def evensStuckLowered : Recursive.Body Signature.empty stuckMembers 1 :=
  (Translated.Recursive.lowerBody stuckMembers evensStuckB).get rfl
def oddsStuckLowered : Recursive.Body Signature.empty stuckMembers 1 :=
  (Translated.Recursive.lowerBody stuckMembers oddsStuckB).get rfl

theorem stuckArity {k : Nat} (f : stuckMembers.Symbol k) : 1 = k := by
  have h := f.property
  change (if f.val = oddsStuckName then some 1 else if f.val = evensStuckName then some 1 else none) =
    some k at h
  split at h
  · exact Option.some.inj h
  · split at h
    · exact Option.some.inj h
    · cases h

/-- Both stuck members are unary, so every measure argument selects X. -/
def stuckArg : Recursive.MeasureArgument stuckMembers := fun f => (0 : Fin 1).cast (stuckArity f)

theorem stuck_arg_eq (arg : Recursive.MeasureArgument stuckMembers) :
    @Eq (Recursive.MeasureArgument stuckMembers) (no_implicit_lambda% @arg)
      (no_implicit_lambda% @stuckArg) := by
  funext k f
  have := (arg f).isLt
  have := stuckArity f
  exact Fin.ext (by simp only [stuckArg, Fin.val_cast]; omega)

/-- The Lean checker's result. SIL-EVENS-STUCK's body is accepted by the certificate that admits
SIL-EVENS, but no certificate accepts SIL-ODDS-STUCK's body: its cross call passes X itself, so no
CDR fact covers it. The edited clique is therefore not admitted by the checker. Separately, the
pinned ACL2 8.7 run found no measure and admitted neither function (`evensStuckAdmitted`,
`oddsStuckAdmitted`). -/
theorem stuck_rejected (arg : Recursive.MeasureArgument stuckMembers) (cert : Recursive.Certificate) :
    evensCert.check arg (arg ⟨evensStuckName, rfl⟩) [] evensStuckLowered = true ∧
      cert.check arg (arg ⟨oddsStuckName, rfl⟩) [] oddsStuckLowered = false ∧
      evensStuckAdmitted = false ∧ oddsStuckAdmitted = false := by
  rw [stuck_arg_eq arg, show arg ⟨evensStuckName, rfl⟩ = 0 from Fin.ext (only_x0 _),
    show arg ⟨oddsStuckName, rfl⟩ = 0 from Fin.ext (only_x0 _)]
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases cert with
  | ite yes no =>
    cases yes with
    | cdr guard => cases guard <;> rfl
    | _ => rfl
  | _ => rfl

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
