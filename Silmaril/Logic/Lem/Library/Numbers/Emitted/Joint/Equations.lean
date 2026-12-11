module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Values

/-! # Equations for the nonword functions used by the numerical assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Standard.VerifiedTargets.Emitted

inductive Operation where
  | rationalPower | realPower | rationalFraction | realFraction | integerRoot | decimal

def Operation.ref (isa : Bool) (o : Operation) : Ref F 0 :=
  let num := if isa then "Lem_num" else "lem_num"
  let mk := fun (k : Elaboration.Key) (a : Ty 0) => Ground.ref Prod.snd (k,a)
  match o with
  | .rationalPower => mk [num,"rationalPowInteger"] (Q.arr (Z.arr Q))
  | .realPower => mk [num,"realPowInteger"] Reals.powTy
  | .rationalFraction => mk (if isa then ["Rat","Fract"] else ["rat","rat_cons"]) (Z.arr (Z.arr Q))
  | .realFraction => mk [num,"realFromFrac"] (Z.arr (Z.arr Reals.R))
  | .integerRoot => mk [num,"integerSqrt"] (Z.arr Z)
  | .decimal => mk [num ++ "_extra","integerOfString"] (Arithmetic.bytes.arr Z)

def divide (isa : Bool) := Source.divide (if isa then .isabelle else .hol)

def Operation.Law (isa : Bool) : (o : Operation) → V (o.ref isa).type → Prop
  | .rationalPower,f => Powers.Equation (divide isa) f
  | .realPower,f => Powers.Equation (α := ℝ) (· / ·) f
  | .rationalFraction,f => ∀ n b : Int, f n b = divide isa (Rat.ofInt n) (Rat.ofInt b)
  | .realFraction,f => ∀ n b : Int, f n b = (n : ℝ) / (b : ℝ)
  | .integerRoot,f => ∀ n : Int, f n = Reals.integerRoot isa n
  | .decimal,f => ∀ s : List UInt8, f s = Decimal.signed s
      (if isa then Decimal.helper 0 (Decimal.magnitude s).reverse else Int.ofNat (toNum (Decimal.magnitude s)))

noncomputable def run (isa : Bool) (r : Ref F 0) : V r.type :=
  letI := Native.D
  r.eval (model isa) Fin.elim0

/-- Use the unfolding equations for the selected operations and
the explicit interpretation for each remaining imported instance. -/
def Equations (isa : Bool) (r : Ref F 0) (v : V r.type) : Prop :=
  (∀ o (h : r = Operation.ref isa o), o.Law isa (h ▸ v)) ∧
    ((∀ o, r ≠ Operation.ref isa o) → v = run isa r)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
