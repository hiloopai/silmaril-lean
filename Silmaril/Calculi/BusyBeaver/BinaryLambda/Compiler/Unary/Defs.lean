module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Defs

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler

open Cslib (SKI)
open Nat.Partrec (Code)

/-- The body `f^n x` in the scope of the two Church numeral binders. -/
def churchBody : Nat → Term
  | 0 => .var 0
  | n + 1 => .app (.var 1) (churchBody n)

/-- The Church numeral `λ f x. f^n x` in full β-normal form. -/
def churchNumeral (n : Nat) : Term := .lam (.lam (churchBody n))

/-- Pair the static code index with the run-time argument. -/
def packInput (code : Code) (input : Term) : Term :=
  .app (.app (ofSKI SKI.NatPair) (ofSKI (SKI.toChurch (Encodable.encode code)))) input

/-- A closed unary program. Its argument is a Church numeral, and the program
packs the code index and argument in BLC for the bounded search. The
bounded evaluator code is supplied once at compilation time. -/
def compileUnaryWith (q c : Code) : Term :=
  .lam (search (query q) (packInput c (.var 0)) (ofSKI (SKI.toChurch 0)))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler
