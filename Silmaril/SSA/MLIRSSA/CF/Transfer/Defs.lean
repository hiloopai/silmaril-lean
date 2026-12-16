module

public import Silmaril.SSA.MLIRSSA.CF.Validation.Thms
public import Silmaril.SSA.MLIRSSA.CF.Enumeration.Thms
public import Silmaril.SSA.MLIRSSA.CF.Thms
public import Silmaril.SSA.MLIR.CF.SwitchAssert.Thms

/-! Compare the complete block transfers of two MLIR graphs on a shared
label table. The test is finite and independent of execution fuel. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Transfer

open MLIR.Arith (Env Width)
open MLIR.CF (Cfg Frame)
open MLIR.Pure (OpSignature Eval)
open Validation (allInputs equal equal_iff)

universe u v

variable {D : List (List Width)} {I R : List Width} {O : OpSignature}
  {B : List Width → List Width → Type u} {M : Type → Type v} [Monad M]

scoped instance envEq (A : List Width) : DecidableEq (Env A) :=
  fun x y => decidable_of_iff (equal x y = true) (equal_iff x y)

scoped instance frameEq : (D : List (List Width)) → DecidableEq (Frame (Label D))
  | [] => fun x _ => nomatch x.label
  | A :: D =>
    letI := frameEq D
    (splitFrame A D).decidableEq

/-- Keep the position of each destination, even at identical profiles. -/
def allLabels : (D : List (List Width)) → (∀ {A}, Label D A → Bool) → Bool
  | [], _ => true
  | _ :: ds, test => test .head && allLabels ds (fun l => test (.tail l))

/-- A table of functions, without evaluating any block yet. -/
structure Table (D : List (List Width)) (I : List Width) (V : Type v) where
  entry : Env I → V
  next : ∀ {A}, Label D A → Env (A ++ I) → V

/-- Enumerate inputs to the entry and each successor. Equality must include
the entire transfer, including any effects represented by V. -/
def check {V : Type v} [DecidableEq V] (a b : Table D I V) : Bool :=
  allInputs I (fun x => decide (a.entry x = b.entry x)) &&
    allLabels D (fun {A} l => allInputs (A ++ I) (fun x => decide (a.next l x = b.next l x)))

def basic (g : Cfg O (Label D) I R) (ev : Eval O) : Table D I (Reply D R) where
  entry := execute ev g.entry
  next l := execute ev (g.block l)

/-- The result can be a whole monadic computation. Checking that case requires
executable equality of those computations. Symbolic equality needs no decider. -/
def ordered (g : MLIR.CF.Ordered.Cfg B (Label D) I R)
    (ev : ∀ {A K}, B A K → Env A → M (Env K)) : Table D I (M (Reply D R)) where
  entry := g.entry.eval ev
  next l := (g.block l).eval ev

/-- Failure at this stage is an assertion abort. There is no fuel exhaustion
inside the evaluation of a switch/assert block. -/
def switches (g : MLIR.CF.SwitchAssert.Cfg O (Label D) I R) (ev : Eval O) :
    Table D I (Option (Reply D R)) where
  entry := g.entry.eval ev
  next l := (g.block l).eval ev

end Silmaril.MLIRSSA.CF.Transfer
