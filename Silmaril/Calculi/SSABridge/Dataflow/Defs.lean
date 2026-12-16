module

public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.Calculi.SSABridge.Equations.Thms
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-!
# Sharing and parallel evaluation of open λ_iter expressions

New Silmaril comparisons for Neel Krishnaswami's intrinsic calculus.
Inputs and all primitive results inhabit a base type. A binary operation
is pure. A unary request can have effects and depends on its argument.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope

/-- The two families of symbols are arbitrary, and remain disjoint in the bridge. -/
abbrev sig (P E : Type) : SSA.Sig where
  Base := Unit
  POp := P
  EOp := E
  psrc _ := .prod (.base ()) (.base ())
  ptrg _ := .base ()
  esrc _ := .base ()
  etrg _ := .base ()

scoped instance (P E : Type) : HasTy (Op (sig P E)) (Ty Unit) := instHasTyOpTyBase (S := sig P E)

abbrev A := SSA.Ty.base ()
abbrev Γ := [A, A]
abbrev B := typeCode A
abbrev β : BoundCtx (Ty Unit) 2 := .snoc (.snoc .nil B) B

/-- Ordered trees distinguish the two inputs as well as each primitive and its arguments. -/
inductive Tree (P E : Type)
  | input (second : Bool)
  | node (f : P) (a b : Tree P E)
  | request (e : E) (a : Tree P E)
  deriving DecidableEq

/-- A share binds the result once. A fork computes its operands in parallel
in LetParIter. All other presentations use a sequential pair there. -/
inductive Plan (P E : Type)
  | input (second : Bool)
  | node (f : P) (a b : Plan P E)
  | request (e : E) (a : Plan P E)
  | share (f : P) (a : Plan P E)
  | fork (f : P) (a b : Plan P E)

variable {P E : Type}

def Tree.plan : Tree P E → Plan P E
  | .input i => .input i
  | .node f a b => .node f a.plan b.plan
  | .request e a => .request e a.plan

namespace Plan

def tree : Plan P E → Tree P E
  | .input i => .input i
  | .node f a b | .fork f a b => .node f a.tree b.tree
  | .request e a => .request e a.tree
  | .share f a => .node f a.tree a.tree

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
  | .share _ a => a.pure
  | .fork _ a b => a.pure && b.pure

def source : Plan P E → SSA.Tm (sig P E) .imp Γ A
  | .input false => .var .z
  | .input true => .var (.s .z)
  | .node f a b | .fork f a b => .pop f (.pair a.source b.source)
  | .request e a => .eop e a.source
  | .share f a => .let_ a.source (.pop f (.pair (.var .z) (.var .z)))

def caseCode : Plan P E → LetCase.LocallyNameless.Tm Empty (Op (sig P E)) 2
  | .input false => .bv 0
  | .input true => .bv 1
  | .node f a b | .fork f a b => .op (.pure f) (.pair a.caseCode b.caseCode)
  | .request e a => .op (.imp e) a.caseCode
  | .share f a => .let₁ a.caseCode (.op (.pure f) (.pair (.bv 0) (.bv 0)))

def parCode : Plan P E → LetParIter.Tm Empty (Op (sig P E)) 2
  | .input false => .bv 0
  | .input true => .bv 1
  | .node f a b => .op (.pure f) (.pair a.parCode b.parCode)
  | .request e a => .op (.imp e) a.parCode
  | .share f a => .let₁ a.parCode (.op (.pure f) (.pair (.bv 0) (.bv 0)))
  | .fork f a b => .op (.pure f) (.par a.parCode b.parCode)

def typing : (a : Plan P E) → Parallel.Derivation (Op (sig P E)) .nil β a.parCode B
  | .input false | .input true => .bv
  | .node _ a b => .op (.pair a.typing b.typing)
  | .request _ a => .op a.typing
  | .share _ a => .let₁ a.typing (.op (.pair .bv .bv))
  | .fork _ a b => .op (.par a.typing b.typing)

end Plan

@[simp] theorem Tree.tree_plan (x : Tree P E) : x.plan.tree = x := by
  induction x <;> simp_all [plan, Plan.tree]

@[simp] theorem Tree.admitted_plan (x : Tree P E) : x.plan.admitted := by
  induction x <;> simp_all [plan, Plan.admitted]

theorem Plan.admitted_of_pure (a : Plan P E) : a.pure → a.admitted := by
  induction a <;> simp_all [pure, admitted]

end Silmaril.Calculi.SSABridge.Dataflow
