module

public import Silmaril.Calculi.ForspCategory.Validity.Thms

/-! # Untyped programs with nondeterminism, lexical calls and exceptional exits -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory.Examples

open Forsp

def literal (A : Signature) (d : A.D) : A.Code :=
  Program.word (.data d) (by intro h; cases h)

abbrev rules : Rules Bool Nat := { quote := false }
abbrev alphabet : Signature := ⟨Bool, Nat, Bool, false⟩
abbrev State := ListStore Bool Nat Bool Nat

def invoke : alphabet.Code := Program.word (.sym true) (by intro h; cases h)
def suffix : alphabet.Code := Program.quote (.sym false)

def initial : State := ⟨[(true, .prim true)], [], 0⟩

/-- The returned environment shadows the primitive by a lexical closure. -/
def changed : State := ⟨[(true, .closure (.list [.data 41]) [])], [], 7⟩

def finalState : State := { changed with stack := [.sym false, .data 41] }

/-- A single request can compute, fail, repeat forever, or force an
unanswered request. The two finite replies both change the store. -/
inductive Replies : PrimSpec Bool Nat Bool Nat where
  | compute : Replies true initial (.compute invoke.body, changed)
  | fail : Replies true initial (.fail .underflow, changed)
  | repeat : Replies true initial (.force (.prim true), initial)
  | block : Replies true initial (.force (.prim false), initial)

/-- A deliberately lossy convention observing only successful returns
whose stack has exactly one element. -/
def singletonStack : View Bool Nat Bool Nat Unit Unit where
  input _ st := st = initial
  output _ _ r _ := ∃ st, r = .ok st ∧ st.stack.length = 1

def projected : Model alphabet := Model.concrete rules Replies singletonStack

end Silmaril.Calculi.ForspCategory.Examples
