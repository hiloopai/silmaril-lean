module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims
public import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms

/-! # Kernel operations in the two printed rational reconstruction claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted

open Core Standard.VerifiedTargets.Emitted
open scoped Core

abbrev Q : Ty 0 := Rational.ty
abbrev Z : Ty 0 := Scalar.integer
abbrev N : Ty 0 := Scalar.numeral
abbrev proj := Q.arr Z
abbrev openTy := proj.arr (proj.arr .bool)

inductive Claim where
  | negative | reduced
  deriving DecidableEq, Repr

def Claim.label : Claim → String
  | .negative => "rational_test28"
  | .reduced => "rational_test29"

def Claim.key (c : Claim) : Elaboration.Key := ["Num", c.label]

def Claim.n : Claim → Int
  | .negative => -11
  | .reduced => 8

def Claim.input (c : Claim) := Rat.divInt c.n 4

def Claim.rhs (c : Claim) (x : Rat) := match c with
  | .negative => x
  | .reduced => Rat.ofInt 2

/-- The two parameters of the HOL4 goal are functions, not constants
introduced by a theory. Also keep the unspecified reciprocal at zero. -/
def Claim.test (c : Claim) (z : Rat) (a b : Rat → Int) : Bool :=
  let x := c.input
  decide (Rational.divide Standard.holNumbers z (Rat.ofInt (a x)) (Rat.ofInt (b x)) = c.rhs x)

def denominator (q : Rat) : Int := .ofNat q.den

namespace Native

inductive Op where
  | zero | bit1 | bit2 | numeral | inject | neg | ofInt | cons | num | den | div | eq | holLet
  | one | low | high | integer | intOne | fract | quotient | fst | snd | isaLet
  deriving DecidableEq, Repr

def Op.ty : Op → Ty 0
  | .zero => .nat
  | .bit1 | .bit2 | .numeral => .arr .nat .nat
  | .inject => .arr .nat Z
  | .neg => Z.arr Z
  | .ofInt => Z.arr Q
  | .cons | .fract => Z.arr (Z.arr Q)
  | .num => proj
  | .den => Q.arr .nat
  | .div => Q.arr (Q.arr Q)
  | .eq => Q.arr (Q.arr .bool)
  | .holLet => (Q.arr .bool).arr (Q.arr .bool)
  | .isaLet => Q.arr ((Q.arr .bool).arr .bool)
  | .one => N
  | .low | .high => N.arr N
  | .integer => N.arr Z
  | .intOne => Z
  | .quotient => Q.arr (Z.prod Z)
  | .fst | .snd => (Z.prod Z).arr Z

abbrev F := Ground.fragment Op.ty
abbrev ref := Ground.ref Op.ty

def Op.name (isa : Bool) : Op → Elaboration.Key
  | .zero => ["arithmetic", "ZERO"]
  | .bit1 => ["arithmetic", "BIT1"]
  | .bit2 => ["arithmetic", "BIT2"]
  | .numeral => ["arithmetic", "NUMERAL"]
  | .inject => ["integer", "int_of_num"]
  | .neg => if isa then ["Groups", "uminus_class.uminus"] else ["integer", "int_neg"]
  | .ofInt => ["rat", "rat_of_int"]
  | .cons => ["rat", "rat_cons"]
  | .num => ["rat", "RATN"]
  | .den => ["rat", "RATD"]
  | .div => if isa then ["Rings", "divide_class.divide"] else ["rat", "rat_div"]
  | .eq => if isa then ["HOL", "eq"] else ["min", "="]
  | .holLet => ["bool", "LET"]
  | .one => ["Num", "num.One"]
  | .low => ["Num", "num.Bit0"]
  | .high => ["Num", "num.Bit1"]
  | .integer => ["Num", "numeral_class.numeral"]
  | .intOne => ["Groups", "one_class.one"]
  | .fract => ["Rat", "Fract"]
  | .quotient => ["Rat", "quotient_of"]
  | .fst => ["Product_Type", "prod.fst"]
  | .snd => ["Product_Type", "prod.snd"]
  | .isaLet => ["HOL", "Let"]

def ops (isa : Bool) : List Op :=
  [.neg, .div, .eq] ++ if isa then
    [.one, .low, .high, .integer, .intOne, .fract, .quotient, .fst, .snd, .isaLet]
  else [.zero, .bit1, .bit2, .numeral, .inject, .ofInt, .cons, .num, .den, .holLet]

def table (isa : Bool) : ImportsTable F :=
  ⟨fun r => Op.name isa (Ground.op r.sym), (ops isa).map ref⟩

abbrev D := Rational.types (Standard.realBase .unit)

/-- HOL4's bijective binary digits are 1 and 2. Isabelle uses 0 and 1
above the positive base One. Store the predecessor of that positive number. -/
def model (isa : Bool) (z : Rat) : @Model D F
  | _, .op .zero, _ => (0 : Nat)
  | _, .op .bit1, _ | _, .op .low, _ => fun (n : Nat) => 2*n+1
  | _, .op .bit2, _ | _, .op .high, _ => fun (n : Nat) => 2*n+2
  | _, .op .numeral, _ => id
  | _, .op .inject, _ => Int.ofNat
  | _, .op .integer, _ => fun (n : Nat) => Int.ofNat (n+1)
  | _, .op .neg, _ => Int.neg
  | _, .op .ofInt, _ => Rat.ofInt
  | _, .op .cons, _ => Rational.holCons z
  | _, .op .num, _ => Rat.num
  | _, .op .den, _ => Rat.den
  | _, .op .div, _ => if isa then Rational.divide .isabelle () else Rational.divide Standard.holNumbers z
  | _, .op .eq, _ => fun (x y : Rat) => decide (x = y)
  | _, .op .holLet, _ => fun f x => f x
  | _, .op .one, _ => (0 : Nat)
  | _, .op .intOne, _ => (1 : Int)
  | _, .op .fract, _ => Rat.divInt
  | _, .op .quotient, _ => fun (q : Rat) => (q.num, denominator q)
  | _, .op .fst, _ => Prod.fst
  | _, .op .snd, _ => Prod.snd
  | _, .op .isaLet, _ => fun x f => f x

variable {d : Nat} {Γ : Ctx 0 d}

abbrev g (o : Op) : Term F Γ (ref o).type := .global (ref o)

def holInt (bits : List Bool) : Term F Γ Z :=
  .app (g .inject) (.app (g .numeral)
    (bits.foldr (fun b x => if b then .app (g .bit2) x else .app (g .bit1) x) (g .zero)))

def isaInt (bits : List Bool) : Term F Γ Z :=
  .app (g .integer)
    (bits.foldr (fun b x => if b then .app (g .high) x else .app (g .low) x) (g .one))

def signed (isa : Bool) : Claim → Term F Γ Z
  | .negative => .app (g .neg) (if isa then isaInt [true,true,false] else holInt [false,false,true])
  | .reduced => if isa then isaInt [false,false,false] else holInt [true,false,false]

def input (isa : Bool) (c : Claim) : Term F Γ Q :=
  if isa then lem_app% (g .fract) [signed true c, isaInt [false,false]]
  else lem_app% (g .cons) [signed false c, holInt [true,false]]

def castInt (isa : Bool) (x : Term F Γ Z) : Term F Γ Q :=
  if isa then lem_app% (g .fract) [x, g .intOne] else .app (g .ofInt) x

def body (isa : Bool) (c : Claim) (n b : Term F (Γ.push Q) Z) : Term F (Γ.push Q) .bool :=
  let rhs := match c with
    | .negative => .var 0
    | .reduced => castInt isa (if isa then isaInt [false] else holInt [true])
  lem_app% (g .eq) [lem_app% (g .div) [castInt isa n, castInt isa b], rhs]

/-- Preserve the two let argument orders and the actual conversion of
HOL4's natural denominator. -/
def closed (isa : Bool) (c : Claim) : Elaboration.ClosedBool F :=
  if isa then
    let pair := .app (g .quotient) (.var 0)
    lem_app% (g .isaLet) [input true c, .lam (body true c (.app (g .fst) pair) (.app (g .snd) pair))]
  else
    let b := .lam (.app (g .inject) (.app (g .den) (.var 0)))
    lem_app% (g .holLet) [.lam (body false c (.app (g .num) (.var 0)) (.app b (.var 0))), input false c]

def raw (c : Claim) : Term F Fin.elim0 openTy :=
  .lam (.lam (lem_app% (g .holLet)
    [.lam (body false c (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))), input false c]))

end Native
end Silmaril.Logic.Lem.Library.Numbers.Emitted
