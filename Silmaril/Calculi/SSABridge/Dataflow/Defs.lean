module

public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.Calculi.SSABridge.Equations.Thms
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-!
# Sharing and parallel evaluation of open λ_iter expressions

New Silmaril comparisons for Neel Krishnaswami's intrinsic calculus.
A binary operation is pure. A unary request can have effects and depends
on its argument. Three additional instructions control branching and feedback.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope

/-- Effectful data and control instructions. The branch selector and loop
decision are independent and both can supply new payloads. -/
inductive Action (E : Type)
  | read (e : E)
  | start
  | select
  | step

/-- Both data alphabets are arbitrary, and disjoint from the control instructions. -/
abbrev sig (P E : Type) : SSA.Sig where
  Base := Unit
  POp := P
  EOp := Action E
  psrc _ := .prod (.base ()) (.base ())
  ptrg _ := .base ()
  esrc
    | .start => .unit
    | .read _ | .select | .step => .base ()
  etrg
    | .start | .read _ => .base ()
    | .select | .step => .sum (.base ()) (.base ())

scoped instance (P E : Type) : HasTy (Op (sig P E)) (Ty Unit) := instHasTyOpTyBase (S := sig P E)

abbrev A := SSA.Ty.base ()
abbrev Γ := [A, A]
abbrev B := typeCode A
abbrev β : BoundCtx (Ty Unit) 2 := .snoc (.snoc .nil B) B

/-- A share binds the result once. A fork computes its operands in parallel
in LetParIter. All other presentations use a sequential pair there. -/
inductive Plan (P E : Type)
  | input (second : Bool)
  | node (f : P) (a b : Plan P E)
  | request (e : E) (a : Plan P E)
  | share (f : P) (a : Plan P E)
  | fork (f : P) (a b : Plan P E)
  deriving DecidableEq

variable {P E : Type}

namespace Plan

def pure : Plan P E → Bool
  | .input _ => true
  | .node _ a b | .fork _ a b => a.pure && b.pure
  | .request _ _ => false
  | .share _ a => a.pure

/-- Effects can nest arbitrarily in the sequential part of a plan. -/
def admitted : Plan P E → Bool
  | .input _ => true
  | .node _ a b => a.admitted && b.admitted
  | .request _ a => a.admitted
  | .share _ a => a.admitted
  | .fork _ a b => a.pure && b.pure

/-- Sequential normal form. Keep a share exactly when its operand
contains a request. Independent copies could receive different answers. -/
def normal : Plan P E → Plan P E
  | .input i => .input i
  | .node f a b | .fork f a b => .node f a.normal b.normal
  | .request e a => .request e a.normal
  | .share f a => if a.pure then .node f a.normal a.normal else .share f a.normal

/-- Sequential plans with no remaining pure shares. -/
inductive Reduced : Plan P E → Prop
  | input (i) : Reduced (.input i)
  | node {a b} (f) : Reduced a → Reduced b → Reduced (.node f a b)
  | request {a} (e) : Reduced a → Reduced (.request e a)
  | share {a} (f) : Reduced a → a.pure = false → Reduced (.share f a)

/-- Replace only parallel pairs, retaining even syntactic pure shares. -/
def serial : Plan P E → Plan P E
  | .input i => .input i
  | .node f a b | .fork f a b => .node f a.serial b.serial
  | .request e a => .request e a.serial
  | .share f a => .share f a.serial

def source : Plan P E → SSA.Tm (sig P E) .imp Γ A
  | .input false => .var .z
  | .input true => .var (.s .z)
  | .node f a b | .fork f a b => .pop f (.pair a.source b.source)
  | .request e a => .eop (S := sig P E) (.read e) a.source
  | .share f a => .let_ a.source (.pop f (.pair (.var .z) (.var .z)))

def caseCode : Plan P E → LetCase.LocallyNameless.Tm Empty (Op (sig P E)) 2
  | .input false => .bv 0
  | .input true => .bv 1
  | .node f a b | .fork f a b => .op (.pure f) (.pair a.caseCode b.caseCode)
  | .request e a => .op (.imp (Action.read e)) a.caseCode
  | .share f a => .let₁ a.caseCode (.op (.pure f) (.pair (.bv 0) (.bv 0)))

def parCode : Plan P E → LetParIter.Tm Empty (Op (sig P E)) 2
  | .input false => .bv 0
  | .input true => .bv 1
  | .node f a b => .op (.pure f) (.pair a.parCode b.parCode)
  | .request e a => .op (.imp (Action.read e)) a.parCode
  | .share f a => .let₁ a.parCode (.op (.pure f) (.pair (.bv 0) (.bv 0)))
  | .fork f a b => .op (.pure f) (.par a.parCode b.parCode)

def typing : (a : Plan P E) → Parallel.Derivation (Op (sig P E)) .nil β a.parCode B
  | .input false | .input true => .bv
  | .node _ a b => .op (.pair a.typing b.typing)
  | .request _ a => .op a.typing
  | .share _ a => .let₁ a.typing (.op (.pair .bv .bv))
  | .fork _ a b => .op (.par a.typing b.typing)

@[simp] theorem admitted_serial (a : Plan P E) : a.serial.admitted := by
  induction a <;> simp_all [serial, admitted]

@[simp] theorem source_serial (a : Plan P E) : a.serial.source = a.source := by
  induction a <;> simp_all [serial, source]

theorem admitted_of_pure (a : Plan P E) : a.pure → a.admitted := by
  induction a <;> simp_all [pure, admitted]

@[simp] theorem pure_normal (a : Plan P E) : a.normal.pure = a.pure := by
  induction a <;> simp_all [normal, pure]
  split <;> simp_all [pure]

theorem Reduced.admitted {a : Plan P E} (h : a.Reduced) : a.admitted := by
  induction h <;> simp_all [Plan.admitted]

theorem Reduced.normal_eq {a : Plan P E} (h : a.Reduced) : a.normal = a := by
  induction h <;> simp_all [normal]

end Plan
end Silmaril.Calculi.SSABridge.Dataflow
