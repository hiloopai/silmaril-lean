module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
public import Cslib.Languages.CombinatoryLogic.PartrecToSKI
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LeftmostReduction

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler

open Cslib (SKI)
open Nat.Partrec (Code)

abbrev Lambda := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term Nat

/-- Interpret the codec syntax in CSLib's locally nameless calculus. -/
def toLambda : Term → Lambda
  | .var n => .bvar n
  | .lam b => .abs (toLambda b)
  | .app f a => .app (toLambda f) (toLambda a)

/-- The experimental observation uses full β reduction, including under abstractions. -/
def Normalizes (t : Lambda) : Prop :=
  ∃ u, Relation.ReflTransGen Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta t u ∧
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal u

/-- Encode a closed SKI expression by the usual λ interpretations of S, K and I. -/
def ofSKI : SKI → Term
  | .S => .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
  | .K => .lam (.lam (.var 1))
  | .I => .lam (.var 0)
  | .app f a => .app (ofSKI f) (ofSKI a)

/-- The two canonical Boolean selectors in codec syntax. -/
def selector (b : Bool) : Term := .lam (.lam (.var (if b then 1 else 0)))

def identity : Term := ofSKI .I
def successor : Term := ofSKI SKI.Succ

/-- Test a fuel bound on a prepacked code and input. The argument numeral is
`Nat.pair (Nat.pair (Encodable.encode c) n) fuel`. -/
def boundedHit (packed : Nat) : Bool :=
  let (input, fuel) := packed.unpair
  let (code, n) := input.unpair
  (Code.evaln fuel (Denumerable.ofNat Code code) n).isSome

/-- A query code terminates on every input and returns the exact bounded-hit indicator. -/
def TestCode (q : Code) : Prop :=
  ∀ packed, q.eval packed = Part.some (if boundedHit packed then 1 else 0)

open scoped Cslib.SKI in
/-- An SKI query whose closed probes turn Church 0 and 1 into Church Booleans. -/
def queryPoly (q : Code) : SKI.Polynomial 2 :=
  (↑q.toSKI ⬝' (↑SKI.NatPair ⬝' &0 ⬝' &1)) ⬝' ↑(SKI.K ⬝ SKI.TT) ⬝' ↑SKI.FF

/-- Interpret the compiled SKI query in the codec syntax. -/
def query (q : Code) : Term := ofSKI (queryPoly q).toSKI

/-- A round of the search is `λ self input fuel. test input fuel I
    (self self input (successor fuel))`. The test is supplied as a closed term. -/
def round (test : Term) : Term :=
  .lam (.lam (.lam (.app
    (.app (.app (.app test (.var 1)) (.var 0)) identity)
    (.app (.app (.app (.var 2) (.var 2)) (.var 1)) (.app successor (.var 0))))))

/-- Apply the round to itself to start a search on a given input and fuel. -/
def search (test input fuel : Term) : Term :=
  .app (.app (.app (round test) (round test)) input) fuel

/-- Serialize a compiled program once given a code for the bounded query. -/
def compileWith (q : Code) (c : Code) (n : Nat) : List Bool :=
  encode (search (query q)
    (ofSKI (SKI.toChurch (Nat.pair (Encodable.encode c) n))) (ofSKI (SKI.toChurch 0)))

/-- Decode a complete, closed BLC program and ask whether it β-normalizes. -/
def Halts (word : List Bool) : Prop :=
  ∃ t, decode word = some t ∧ Closed t ∧ Normalizes (toLambda t)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler
