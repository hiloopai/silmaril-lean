module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Thms
public import Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Source
public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Thms
import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms

@[expose] public section

/-!
An `mv-let` caller of the already-checked multiple-value function SIL-TOY-PEEK-BUMP
(`Mv.Upstream`), over the existing SIL-TOY stobj.

The caller's signature adds two externals to `StobjFlow.Upstream.signature`. SIL-TOY-PEEK-BUMP is
interpreted by evaluating its checked body in its own signature, so its declared tuple contract
is `Mv.Upstream.peekBump_contract`. MV-NTH is interpreted as ACL2's logical `Object.mvNth`, the
`Standard.Pure` binding. Everything else is `StobjFlow.Upstream`.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream

open Standard Guards Source
open Silmaril.Logic.ACL2.Standard.FixedLayout
open StobjFlow.Upstream (stobjName stobjs recognizer ofBool_ne_nil readScalar_integer)

def peekBumpName : Name := ⟨"ACL2", "SIL-TOY-PEEK-BUMP"⟩
def mvNthName : Name := ⟨"ACL2", "MV-NTH"⟩

/-- MV-NTH (binary) and SIL-TOY-PEEK-BUMP (unary), then `StobjFlow.Upstream.signature`. -/
def signature : Signature :=
  ⟨fun f => if f = mvNthName then some 2 else if f = peekBumpName then some 1
    else StobjFlow.Upstream.signature.arity f⟩

theorem mvNth_arity {n} (f : signature.Symbol n) (h : f.val = mvNthName) : n = 2 := by
  have := f.property
  simp only [signature, h, ite_true, Option.some.injEq] at this
  exact this.symm

theorem peekBump_ne_mvNth : peekBumpName ≠ mvNthName := by decide

theorem peekBump_arity {n} (f : signature.Symbol n) (h : f.val = peekBumpName) : n = 1 := by
  have := f.property
  simp only [signature, h, peekBump_ne_mvNth, ite_true, ite_false, Option.some.injEq] at this
  exact this.symm

/-- Any other symbol of the caller's signature is a symbol of `StobjFlow.Upstream.signature`. -/
def base {n} (f : signature.Symbol n) (h : f.val ≠ mvNthName) (h' : f.val ≠ peekBumpName) :
    StobjFlow.Upstream.signature.Symbol n :=
  ⟨f.val, by have := f.property; simpa [signature, h, h'] using this⟩

/-- MV-NTH is `Object.mvNth`; SIL-TOY-PEEK-BUMP evaluates its checked body in its own signature. -/
def interpretation : Interpretation signature := fun {_} f args =>
  if h : f.val = mvNthName then
    (args (Fin.cast (mvNth_arity f h).symm 0)).mvNth (args (Fin.cast (mvNth_arity f h).symm 1))
  else if h' : f.val = peekBumpName then
    Mv.Upstream.peekBumpB.eval StobjFlow.Upstream.interpretation
      (fun _ => args (Fin.cast (peekBump_arity f h').symm 0))
  else StobjFlow.Upstream.interpretation (base f h h') args

/-- MV-NTH's guard: a nonnegative integer index, as ACL2's exported guard
`(if (integerp n) (not (< n '0)) 'nil)` says. SIL-TOY-PEEK-BUMP's guard is its exported guard
`(sil-toyp sil-toy)` (`callee_guard`). -/
def guards : GuardTable signature where
  primitive := StobjFlow.Upstream.guards.primitive
  external {_} f args :=
    if h : f.val = mvNthName then
      match (args (Fin.cast (mvNth_arity f h).symm 0)).integerValue? with
      | some k => decide (0 ≤ k)
      | none => false
    else if h' : f.val = peekBumpName then Toy.recognizes (args (Fin.cast (peekBump_arity f h').symm 0))
    else StobjFlow.Upstream.guards.external (base f h h') args

/-- MV-NTH takes and returns no stobj; SIL-TOY-PEEK-BUMP takes SIL-TOY and returns multiple values,
so it has no single stobj output. -/
def flows : FlowTable signature where
  inputs {_} f i :=
    if h : f.val = mvNthName then none
    else if h' : f.val = peekBumpName then some stobjName
    else StobjFlow.Upstream.flows.inputs (base f h h') i
  output {_} f :=
    if h : f.val = mvNthName then none
    else if h' : f.val = peekBumpName then none
    else StobjFlow.Upstream.flows.output (base f h h')

/-- SIL-TOY-PEEK-BUMP's declared multiple-value signature, as ACL2 recorded it. -/
def mvTable : MvTable signature := fun f =>
  if f.val = peekBumpName then some peekBumpStobjsOut else none

def lowered (formals : List Name) (raw : Raw) (h : (lower signature formals raw).isSome = true) :
    Checked signature formals raw := (lower signature formals raw).get h

/-! The callee and the model laws. -/

/-- The callee in this export is the already-checked definition of `Mv.Upstream`. -/
theorem callee_checked :
    peekBumpBody = Mv.Upstream.Source.peekBumpBody ∧ peekBumpFormals = Mv.Upstream.Source.peekBumpFormals ∧
      peekBumpGuard = Mv.Upstream.Source.peekBumpGuard ∧
      peekBumpStobjsIn = Mv.Upstream.Source.peekBumpStobjsIn ∧
      peekBumpStobjsOut = Mv.Upstream.Source.peekBumpStobjsOut ∧ peekBumpCompliant = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The caller's tables give SIL-TOY-PEEK-BUMP its exported signature and guard. -/
theorem callee_tables (x : Object) :
    List.ofFn (flows.inputs ⟨peekBumpName, rfl⟩) = peekBumpStobjsIn ∧
      mvTable ⟨peekBumpName, rfl⟩ = some peekBumpStobjsOut ∧
      (guards.external ⟨peekBumpName, rfl⟩ (fun _ => x) = true ↔
        Mv.Upstream.peekBumpG.eval StobjFlow.Upstream.interpretation (fun _ => x) ≠ Object.nil) := by
  refine ⟨rfl, rfl, ?_⟩
  change Toy.recognizes x = true ↔ Object.ofBool (Toy.recognizes x) ≠ Object.nil
  exact (ofBool_ne_nil _).symm

/-- MV-NTH is interpreted as the `Standard.Pure` binding of ACL2's MV-NTH. -/
theorem mvNth_binding (args : Fin 2 → Object) :
    Pure.binding mvNthName 2 = some (fun args => (args 0).mvNth (args 1)) ∧
      interpretation ⟨mvNthName, rfl⟩ args = (args 0).mvNth (args 1) :=
  ⟨rfl, rfl⟩

theorem tableLaw : TableLaw interpretation guards flows recognizer := by
  intro n f args s hout hguard hinputs
  by_cases h : f.val = mvNthName
  · simp [flows, h] at hout
  by_cases h' : f.val = peekBumpName
  · simp [flows, h'] at hout
  simp only [flows, h, h', dite_false] at hout hinputs
  simp only [guards, h, h', dite_false] at hguard
  have := StobjFlow.Upstream.tableLaw (base f h h') args s hout hguard hinputs
  simpa [interpretation, h, h'] using this

theorem mvTableLaw : MvTableLaw interpretation guards flows mvTable recognizer := by
  intro n f args outs hmt hguard _
  by_cases h' : f.val = peekBumpName
  · simp only [mvTable, h', ite_true, Option.some.injEq] at hmt
    subst hmt
    simp only [guards, h', peekBump_ne_mvNth, dite_true, dite_false] at hguard
    have := (Mv.Upstream.peekBump_contract (fun _ => args (Fin.cast (peekBump_arity f h').symm 0)) hguard).2.1
    rw [show peekBumpStobjsOut = Mv.Upstream.Source.peekBumpStobjsOut from rfl]
    simpa [interpretation, h', peekBump_ne_mvNth] using this
  · simp [mvTable, h'] at hmt

theorem nthLaw : NthLaw interpretation mvNthName := fun f args h =>
  ⟨mvNth_arity f h, by simp [interpretation, h]⟩

/-! The checked caller. -/

def peekRestoreG := lowered peekRestoreFormals peekRestoreGuard rfl
def peekRestoreB := lowered peekRestoreFormals peekRestoreBody rfl

/-- The `mv-let` caller returns SIL-TOY, matching its exported `stobjs-out`. -/
theorem peekRestore_flow : flowCaller stobjs flows mvTable mvNthName peekRestoreB = some (some stobjName) ∧
    peekRestoreStobjsOut = [some stobjName] :=
  ⟨rfl, rfl⟩

/-- The callee's value on a recognized SIL-TOY: `(old-scalar new-stobj)`. -/
theorem peekBump_value (x : Object) :
    interpretation ⟨peekBumpName, rfl⟩ (fun _ => x) =
      Mv.Upstream.peekBumpB.eval StobjFlow.Upstream.interpretation (fun _ => x) := rfl

theorem peekRestore_verified : Verified interpretation guards peekRestoreG peekRestoreB := by
  intro env
  have body : obligation interpretation guards env peekRestoreB =
      ((Toy.recognizes (env ⟨0, by decide⟩) && true) &&
        ((((((Object.integer 0).mvNth (Mv.Upstream.peekBumpB.eval StobjFlow.Upstream.interpretation
              (fun _ => env ⟨0, by decide⟩))).integerp &&
            Toy.recognizes ((Object.integer 1).mvNth (Mv.Upstream.peekBumpB.eval
              StobjFlow.Upstream.interpretation (fun _ => env ⟨0, by decide⟩))))) && true) && true)) := rfl
  have guard : peekRestoreG.eval interpretation env =
      Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [guard, ofBool_ne_nil] at h
  obtain ⟨_, _, recognized, value⟩ := Mv.Upstream.peekBump_contract (fun _ => env ⟨0, by decide⟩) h
  obtain ⟨k, hk⟩ := readScalar_integer h
  have first : (Object.integer 0).mvNth (Mv.Upstream.peekBumpB.eval StobjFlow.Upstream.interpretation
      (fun _ => env ⟨0, by decide⟩)) = Toy.readScalar (env ⟨0, by decide⟩) := by
    rw [value, Object.mvNth_eq_readAt, Object.natRank_integer]
    rfl
  rw [body, h, recognized, first, hk, Object.integerp_integer]
  rfl

/-- The end-to-end contract of the `mv-let` caller: from a recognized SIL-TOY, guarded execution
succeeds with the total logical value, which is a recognized SIL-TOY. Bumping the scalar and then
restoring the old scalar returns the original stobj. -/
theorem peekRestore_contract (env : Fin peekRestoreFormals.length → Object)
    (h : Toy.recognizes (env ⟨0, by decide⟩) = true) :
    guarded interpretation guards env peekRestoreB = some (peekRestoreB.eval interpretation env) ∧
      Toy.recognizes (peekRestoreB.eval interpretation env) = true ∧
      peekRestoreB.eval interpretation env = env ⟨0, by decide⟩ := by
  have obligations := (peekRestore_verified env).2 (by
    show Object.ofBool (Toy.recognizes (env ⟨0, by decide⟩)) ≠ Object.nil
    rw [h]; decide)
  have := caller_contract interpretation guards flows mvTable stobjs recognizer mvNthName tableLaw
    mvTableLaw nthLaw peekRestore_flow.1 (Mv.Upstream.recognized_of rfl env h) obligations
  refine ⟨this.1, this.2 stobjName rfl, ?_⟩
  obtain ⟨_, _, _, value⟩ := Mv.Upstream.peekBump_contract (fun _ => env ⟨0, by decide⟩) h
  have result : peekRestoreB.eval interpretation env =
      Toy.writeScalar ((Object.integer 0).mvNth (Mv.Upstream.peekBumpB.eval
          StobjFlow.Upstream.interpretation (fun _ => env ⟨0, by decide⟩)))
        ((Object.integer 1).mvNth (Mv.Upstream.peekBumpB.eval StobjFlow.Upstream.interpretation
          (fun _ => env ⟨0, by decide⟩))) := rfl
  rw [result, value, Object.mvNth_eq_readAt, Object.mvNth_eq_readAt, Object.natRank_integer,
    Object.natRank_integer]
  obtain ⟨scalar, cells, _, encoded⟩ := (Toy.recognizes_iff_encode _).1 h
  rw [encoded]
  rfl

/-! Rejections. -/

def keepB := lowered keepFormals keepBody rfl
def dropB := lowered dropFormals dropBody rfl
def wholeB := lowered wholeFormals wholeBody rfl

/-- State-position binding: `(mv-let (old new) (sil-toy-peek-bump sil-toy) (cons old new))` binds
the SIL-TOY position to `new`, so the caller check rejects it, as ACL2's translator did. -/
theorem keep_rejected :
    flowCaller stobjs flows mvTable mvNthName keepB = none ∧ keepAdmitted = false ∧
      bindsOuts stobjs peekBumpStobjsOut [⟨"ACL2", "OLD"⟩, ⟨"ACL2", "NEW"⟩] = false :=
  ⟨rfl, rfl, rfl⟩

/-- `(mv-let (old sil-toy) ... (binary-+ old (toy-scalar sil-toy)))` binds SIL-TOY but does not
return it, so the caller check rejects it, as ACL2's translator did. -/
theorem drop_rejected :
    flowCaller stobjs flows mvTable mvNthName dropB = none ∧ dropAdmitted = false ∧
      returnsBound peekBumpStobjsOut none = false :=
  ⟨rfl, rfl, rfl⟩

/-- `(let ((both (sil-toy-peek-bump sil-toy))) both)` uses the multiple values as one value. The
single-value `flow` check alone would accept it; `singleValued` rejects it, as ACL2's translator
did. -/
theorem whole_rejected :
    flowCaller stobjs flows mvTable mvNthName wholeB = none ∧ wholeAdmitted = false ∧
      flow stobjs flows wholeB = some none ∧ singleValued mvTable wholeB = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream
