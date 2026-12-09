module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Thms
public import Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream.Source
public import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The flow check, guarded execution and the state-return contract on the existing SIL-TOY stobj.
Its logical representation is the one the toy DEFSTOBJ export already uses: the two-slot list
read and written by `FixedLayout.Toy.readScalar` and `writeScalar`, recognized by
`FixedLayout.Toy.recognizes`.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream

open Standard Guards Source
open Silmaril.Logic.ACL2.Standard.FixedLayout

def stobjName : Name := ⟨"ACL2", "SIL-TOY"⟩
def toyScalarName : Name := ⟨"ACL2", "TOY-SCALAR"⟩
def updateName : Name := ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
def silToypName : Name := ⟨"ACL2", "SIL-TOYP"⟩
def integerpName : Name := ⟨"COMMON-LISP", "INTEGERP"⟩

/-- UPDATE-TOY-SCALAR with arity two; TOY-SCALAR, SIL-TOYP and INTEGERP, each unary. -/
def signature : Signature :=
  ⟨fun f => if f = updateName then some 2
    else if f = toyScalarName ∨ f = silToypName ∨ f = integerpName then some 1 else none⟩

/-- The toy DEFSTOBJ's checked logical functions, and the supplied INTEGERP. -/
def interpretation : Interpretation signature := fun {n} f args =>
  if h2 : n = 2 then Toy.writeScalar (args (Fin.cast h2.symm 0)) (args (Fin.cast h2.symm 1))
  else if h1 : n = 1 then
    let x := args (Fin.cast h1.symm 0)
    if f.val = toyScalarName then Toy.readScalar x
    else if f.val = silToypName then Toy.recognizer x
    else Object.ofBool x.integerp
  else .nil

/-- Supplied guards, matching ACL2's exported guards (`guard_table`). -/
def guards : GuardTable signature where
  primitive
    | .binaryAdd, args => (args 0).numberp && (args 1).numberp
    | _, _ => true
  external {n} f args :=
    if h2 : n = 2 then (args (Fin.cast h2.symm 0)).integerp && Toy.recognizes (args (Fin.cast h2.symm 1))
    else if h1 : n = 1 then
      if f.val = toyScalarName then Toy.recognizes (args (Fin.cast h1.symm 0)) else true
    else true

/-- The stobj signatures, matching ACL2's exported `stobjs-in` and `stobjs-out` (`flow_table`). -/
def flows : FlowTable signature where
  inputs {n} f i :=
    if n = 2 then (if i.val = 1 then some stobjName else none)
    else if f.val = integerpName then none else some stobjName
  output {n} _ := if n = 2 then some stobjName else none

def stobjs : List Name := [stobjName]

def recognizer (_ : Name) (x : Object) : Bool := Toy.recognizes x

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

/-! Checked correspondence with ACL2's export. -/

/-- The flow table is ACL2's recorded stobj signature of each declared function. -/
theorem flow_table :
    List.ofFn (flows.inputs ⟨toyScalarName, rfl⟩) = toyScalarStobjsIn ∧
      flows.output ⟨toyScalarName, rfl⟩ = toyScalarStobjOut ∧
    List.ofFn (flows.inputs ⟨updateName, rfl⟩) = updateToyScalarStobjsIn ∧
      flows.output ⟨updateName, rfl⟩ = updateToyScalarStobjOut ∧
    List.ofFn (flows.inputs ⟨silToypName, rfl⟩) = silToypStobjsIn ∧
      flows.output ⟨silToypName, rfl⟩ = silToypStobjOut :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ofBool_ne_nil (b : Bool) : Object.ofBool b ≠ Object.nil ↔ b = true := by
  cases b <;> decide

/-- The supplied guards are ACL2's exported guards of the stobj functions, given the checked
SIL-TOYP and the supplied INTEGERP. -/
theorem guard_table (v x : Object) :
    (guards.external ⟨toyScalarName, rfl⟩ (fun _ => x) = true ↔
      (lowered toyScalarFormals toyScalarGuard rfl).eval interpretation (fun _ => x) ≠ Object.nil) ∧
    (guards.external ⟨updateName, rfl⟩ (fun i => if i.val = 0 then v else x) = true ↔
      (lowered updateToyScalarFormals updateToyScalarGuard rfl).eval interpretation
        (fun i => if i.val = 0 then v else x) ≠ Object.nil) := by
  constructor
  · change Toy.recognizes x = true ↔ Object.ofBool (Toy.recognizes x) ≠ Object.nil
    exact (ofBool_ne_nil _).symm
  · change (v.integerp && Toy.recognizes x) = true ↔
      (if Object.ofBool v.integerp = Object.nil then Object.nil else Object.ofBool (Toy.recognizes x)) ≠
        Object.nil
    cases v.integerp <;> cases Toy.recognizes x <;> decide

/-- The supplied accessor and updater are the toy DEFSTOBJ's checked logical bodies. -/
theorem stobj_functions (v x : Object) :
    interpretation ⟨toyScalarName, rfl⟩ (fun _ => x) = FixedLayout.Source.readScalar x ∧
      interpretation ⟨updateName, rfl⟩ (fun i => if i.val = 0 then v else x) =
        FixedLayout.Source.writeScalar v x ∧
      interpretation ⟨silToypName, rfl⟩ (fun _ => x) = FixedLayout.Source.recognizer x :=
  ⟨Toy.readScalar_source x, Toy.writeScalar_source v x, Toy.recognizer_source x⟩

/-- Model law: an UPDATE-TOY-SCALAR call meeting its guard returns a recognized stobj. -/
theorem tableLaw : TableLaw interpretation guards flows recognizer := by
  intro n f args s hout hguard _
  by_cases h2 : n = 2
  · subst h2
    simp only [guards, dite_true, Bool.and_eq_true] at hguard
    obtain ⟨hint, hrec⟩ := hguard
    unfold Object.integerp at hint
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hint
    have value := (Object.integerValue?_eq_some_iff _ k).1 hk
    change Toy.recognizes (Toy.writeScalar (args (Fin.cast rfl 0)) (args (Fin.cast rfl 1))) = true
    rw [value]
    exact Toy.writeScalar_preserves _ hrec k
  · simp [flows, h2] at hout

/-! The accepted definitions, lowered by the existing checker. -/

def bumpG := lowered bumpFormals bumpGuard rfl
def bumpB := lowered bumpFormals bumpBody rfl
def rebindG := lowered rebindFormals rebindGuard rfl
def rebindB := lowered rebindFormals rebindBody rfl
def offGuardG := lowered offGuardFormals offGuardGuard rfl
def offGuardB := lowered offGuardFormals offGuardBody rfl

theorem readScalar_integer {x : Object} (h : Toy.recognizes x = true) :
    ∃ k, Toy.readScalar x = Object.integer k := by
  obtain ⟨k, cells, _, rfl⟩ := (Toy.recognizes_iff_encode x).1 h
  exact ⟨k, rfl⟩

theorem add_integers (a b : Int) :
    (Object.integer a).binaryAdd (.integer b) = .integer (a + b) := by
  simp only [Object.binaryAdd, Object.integer, Object.real, Object.imag, Object.ofParts]
  norm_num

/-- `(update-toy-scalar (binary-+ '1 (toy-scalar sil-toy)) sil-toy)` returns SIL-TOY. -/
theorem bump_flow : flow stobjs flows bumpB = some (some stobjName) := rfl

theorem bump_verified : Verified interpretation guards bumpG bumpB := by
  intro env
  have body : obligation interpretation guards env bumpB =
      ((((Toy.recognizes (env ⟨0, by decide⟩) && true) &&
          ((Object.integer 1).numberp && (Toy.readScalar (env ⟨0, by decide⟩)).numberp)) && true) &&
        (((Object.integer 1).binaryAdd (Toy.readScalar (env ⟨0, by decide⟩))).integerp &&
          Toy.recognizes (env ⟨0, by decide⟩))) := rfl
  have guard : bumpG.eval interpretation env = Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  obtain ⟨k, hk⟩ := readScalar_integer h
  rw [body, h, hk, add_integers]
  rfl

/-- The state-return contract for `silmaril`'s bump: from a recognized SIL-TOY, guarded execution
succeeds with the logical value, which is the recognized stobj with its scalar incremented. -/
theorem bump_contract (env : Fin bumpFormals.length → Object)
    (h : Toy.recognizes (env ⟨0, by decide⟩) = true) :
    guarded interpretation guards env bumpB = some (bumpB.eval interpretation env) ∧
      Toy.recognizes (bumpB.eval interpretation env) = true ∧
      bumpB.eval interpretation env =
        Toy.writeScalar ((Object.integer 1).binaryAdd (Toy.readScalar (env ⟨0, by decide⟩)))
          (env ⟨0, by decide⟩) := by
  have recognized : Recognized stobjs recognizer env := by
    intro i _
    have : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [bumpFormals] at this; omega)
    subst this
    exact h
  have obligations := ((bump_verified env).2 (by
    show Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [h]; decide))
  have := contract interpretation guards flows stobjs recognizer tableLaw bump_flow recognized obligations
  exact ⟨this.1, this.2, rfl⟩

/-- Rebinding SIL-TOY to an updated stobj, then updating again, returns SIL-TOY. -/
theorem rebind_flow : flow stobjs flows rebindB = some (some stobjName) := rfl

theorem rebind_verified : Verified interpretation guards rebindG rebindB := by
  intro env
  have body : obligation interpretation guards env rebindB =
      ((((Object.integer 1).integerp && Toy.recognizes (env ⟨0, by decide⟩)) && true) &&
        ((Object.integer 2).integerp &&
          Toy.recognizes (Toy.writeScalar (Object.integer 1) (env ⟨0, by decide⟩)))) := rfl
  have guard : rebindG.eval interpretation env =
      Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  rw [body, h, Toy.writeScalar_preserves _ h 1]
  rfl

/-! Rejections. -/

/-- `(update-toy-scalar 'nil sil-toy)` passes the flow check, but its guard obligation fails, so
guarded execution stops; total evaluation would return an unrecognized object. -/
theorem offGuard_rejected :
    flow stobjs flows offGuardB = some (some stobjName) ∧ offGuardCompliant = false ∧
      ¬ Verified interpretation guards offGuardG offGuardB ∧
      guarded interpretation guards (scope := offGuardFormals) (fun _ => Toy.initial) offGuardB = none ∧
      Toy.recognizes (offGuardB.eval interpretation (scope := offGuardFormals) (fun _ => Toy.initial)) =
        false := by
  refine ⟨rfl, rfl, fun verified => ?_, ?_, ?_⟩
  · have := (verified fun _ => Toy.initial).2 (by
      show Object.ofBool (Toy.recognizes Toy.initial) ≠ Object.nil
      rw [Toy.initial_recognized]; decide)
    exact absurd this (by
      show ¬((true && true) && ((Object.nil).integerp && Toy.recognizes Toy.initial)) = true
      decide)
  · rfl
  · show Toy.recognizes (Toy.writeScalar Object.nil Toy.initial) = false
    decide

def loseB := lowered loseFormals loseBody rfl
def fakeB := lowered fakeFormals fakeBody rfl
def wrapB := lowered wrapFormals wrapBody rfl

/-- The three misuses ACL2's translator rejected are rejected by the flow check: an updated stobj
passed where the stobj variable is required, an ordinary list bound to the stobj name, and a
stobj returned where an ordinary value is required. -/
theorem misuses_rejected :
    flow stobjs flows loseB = none ∧ loseAdmitted = false ∧
    flow stobjs flows fakeB = none ∧ fakeAdmitted = false ∧
    flow stobjs flows wrapB = none ∧ wrapAdmitted = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On the six definitions, the flow check accepts exactly those ACL2's translator admitted. -/
theorem acl2_translation_agreement :
    (flow stobjs flows bumpB).isSome ∧ (flow stobjs flows rebindB).isSome ∧
      (flow stobjs flows offGuardB).isSome ∧
    (flow stobjs flows loseB).isSome = loseAdmitted ∧ (flow stobjs flows fakeB).isSome = fakeAdmitted ∧
      (flow stobjs flows wrapB).isSome = wrapAdmitted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state-return contract for the rebinding definition. -/
theorem rebind_contract (env : Fin rebindFormals.length → Object)
    (h : Toy.recognizes (env ⟨0, by decide⟩) = true) :
    guarded interpretation guards env rebindB = some (rebindB.eval interpretation env) ∧
      Toy.recognizes (rebindB.eval interpretation env) = true ∧
      rebindB.eval interpretation env =
        Toy.writeScalar (Object.integer 2) (Toy.writeScalar (Object.integer 1) (env ⟨0, by decide⟩)) := by
  have recognized : Recognized stobjs recognizer env := by
    intro i _
    have : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [rebindFormals] at this; omega)
    subst this
    exact h
  have obligations := ((rebind_verified env).2 (by
    show Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [h]; decide))
  have := contract interpretation guards flows stobjs recognizer tableLaw rebind_flow recognized obligations
  exact ⟨this.1, this.2, rfl⟩

end Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream
