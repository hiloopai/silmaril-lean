module

public import Silmaril.Semantics.ITree.Defs

/-! Program algebra in the finite or infinite instruction-stream presentation.
See J. A. Bergstra and M. E. Loots, "Program Algebra for Sequential Code",
Journal of Logic and Algebraic Programming 51(2), 2002, pp. 125–156. -/

@[expose] public section

namespace Silmaril.Semantics.PGA

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis)

inductive Prim (A : Type) where
  | basic (action : A)
  | posTest (action : A)
  | negTest (action : A)
  | jump (distance : Nat)
  | halt

/-- Finite programs can be extended; an infinite program absorbs its suffix.
The empty finite stream is the identity for sequencing. -/
inductive Seq (A : Type) where
  | finite (code : List (Prim A))
  | infinite (code : Nat → Prim A)

variable {A : Type}

def Seq.prim (p : Prim A) : Seq A := .finite [p]

def Seq.at : Seq A → Nat → Prim A
  | .finite xs, pc => xs[pc]?.getD (.jump 0)
  | .infinite xs, pc => xs pc

def Seq.seq : Seq A → Seq A → Seq A
  | .finite xs, .finite ys => .finite (xs ++ ys)
  | .finite xs, .infinite ys => .infinite (fun pc => if pc < xs.length then
      xs[pc]?.getD (.jump 0) else ys (pc - xs.length))
  | .infinite xs, _ => .infinite xs

def Seq.power (x : Seq A) : Nat → Seq A
  | 0 => .finite []
  | n + 1 => x.seq (x.power n)

def period (xs : List (Prim A)) (pc : Nat) : Prim A :=
  xs[pc % xs.length]?.getD (.jump 0)

def Seq.rep : Seq A → Seq A
  | .finite [] => .infinite (fun _ => .jump 0)
  | .finite (x :: xs) => .infinite (period (x :: xs))
  | .infinite xs => .infinite xs

inductive BoolEvent (A : Type) : Type → Type where
  | action (a : A) : BoolEvent A Bool

/-- One control step. A zero jump recurs at the same cursor, as does falling
off a finite program. Test replies select between advancing and skipping. -/
def body (prog : Seq A) (pc : Nat) : Tree (BoolEvent A) (PUnit ⊕ Nat) :=
  match prog.at pc with
  | .halt => pure (.inl ())
  | .jump k => pure (.inr (pc + k))
  | .basic a => vis (.action a) (fun _ => pure (.inr (pc + 1)))
  | .posTest a => vis (.action a) (fun b => pure (.inr (pc + if b then 1 else 2)))
  | .negTest a => vis (.action a) (fun b => pure (.inr (pc + if b then 2 else 1)))

noncomputable def extractAt (prog : Seq A) (pc : Nat) : Tree (BoolEvent A) PUnit :=
  iter (body prog) pc

noncomputable def extract (prog : Seq A) : Tree (BoolEvent A) PUnit := extractAt prog 0

end Silmaril.Semantics.PGA
