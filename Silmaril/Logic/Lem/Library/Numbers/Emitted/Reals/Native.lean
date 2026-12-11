module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Values

/-! # Mathematical interpretations for the real and rounding readbacks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Standard.VerifiedTargets.Emitted

inductive Symbol where
  | prim (p : Prim)
  | zeroN | numZero | bit1 | bit2 | num | toInt | ofNat | intNeg
  | one | high | low | intNum | intOne | intZero | natNum
  | zeroR | oneR | frac | neg | abs | min | max | choose | eqR | eqZ | not | integerSqrt
  | pow | zpow
  deriving DecidableEq

abbrev Symbol.ty : Symbol → Ty 0
  | .prim p => p.ty
  | .zeroN | .numZero => .nat
  | .bit1 | .bit2 | .num => .arr .nat .nat
  | .toInt => .arr .nat Z
  | .ofNat => .arr .nat R
  | .intNeg | .integerSqrt => Z.arr Z
  | .one => N
  | .high | .low => N.arr N
  | .intNum => N.arr Z
  | .intOne | .intZero => Z
  | .natNum => N.arr .nat
  | .zeroR | .oneR => R
  | .frac => Z.arr (Z.arr R)
  | .neg | .abs => R.arr R
  | .min | .max => binary R
  | .choose => .arr .bool (binary R)
  | .eqR => comparison R
  | .eqZ => comparison Z
  | .not => .arr .bool .bool
  | .pow => R.arr (.arr .nat R)
  | .zpow => R.arr (Z.arr R)

def symbols (isa : Bool) : List Symbol :=
  [.prim .div,.prim .floor,.prim .ceil,.intNeg,.eqR,.eqZ,.not,.frac,.integerSqrt,.min,.max,.pow,.zpow] ++
  [Scalar.Arithmetic.add,.minus,.mult].map (fun f => .prim (.arith f)) ++
  (if isa then [.lt,.le] else Arithmetic.tests).map (fun c => .prim (.test c)) ++
  if isa then [.prim .numeral,.one,.high,.low,.intNum,.intOne,.intZero,.natNum,.zeroR,.oneR,.neg,.abs]
  else [.zeroN,.numZero,.bit1,.bit2,.num,.toInt,.ofNat,.choose]

def Symbol.key (isa : Bool) (s : Symbol) : Elaboration.Key :=
  let pair := fun h x i y => if isa then [i,y] else [h,x]
  let lib := fun n => pair "lem_num" n "Lem_num" n
  let real := pair "realax"
  let grp := fun x n => real x "Groups" (n ++ "_class." ++ n)
  let ord := fun x n => real x "Orderings" ("ord_class." ++ n)
  let digit := Native.Op.name isa
  match s with
  | .zeroN => digit .zero | .bit1 => digit .bit1 | .bit2 => digit .bit2 | .num => digit .numeral
  | .toInt => digit .inject | .intNeg => digit .neg
  | .numZero => ["num","0"] | .ofNat => ["realax","real_of_num"]
  | .one => digit .one | .high => digit .high | .low => digit .low
  | .intNum | .natNum | .prim .numeral => digit .integer
  | .intOne | .oneR => digit .intOne
  | .intZero | .zeroR => ["Groups","zero_class.zero"]
  | .prim (.arith .add) => grp "real_add" "plus"
  | .prim (.arith .minus) => grp "real_sub" "minus"
  | .prim (.arith .mult) => grp "real_mul" "times"
  | .prim .div => real "/" "Rings" "divide_class.divide"
  | .prim (.test .lt) => ord "real_lt" "less" | .prim (.test .le) => ord "real_lte" "less_eq"
  | .prim (.test .gt) => ["realax","real_gt"] | .prim (.test .ge) => ["realax","real_ge"]
  | .prim .floor => pair "intreal" "INT_FLOOR" "Archimedean_Field" "floor_ceiling_class.floor"
  | .prim .ceil => pair "intreal" "INT_CEILING" "Archimedean_Field" "ceiling"
  | .prim .integer | .prim .sqrt => []
  | .frac => lib "realFromFrac" | .integerSqrt => lib "integerSqrt"
  | .min => ord "min" "min" | .max => ord "max" "max"
  | .neg => digit .neg | .abs => ["Groups","abs_class.abs"]
  | .choose => ["bool","COND"]
  | .eqR | .eqZ => digit .eq
  | .not => pair "bool" "~" "HOL" "Not"
  | .pow => real "pow" "Power" "power_class.power"
  | .zpow => lib "realPowInteger"

abbrev F := Ground.fragment Symbol.ty

def table (isa : Bool) : ImportsTable F :=
  ⟨fun r => (Ground.op r.sym).key isa, (symbols isa).map (Ground.ref Symbol.ty)⟩

noncomputable def Symbol.run (isa : Bool) : (s : Symbol) → V .unit s.ty
  | .prim .numeral => fun (n : Nat) => (Arithmetic.fromDigit n : ℝ)
  | .prim p => p.run .unit isa
  | .zeroN | .numZero => (0 : Nat)
  | .bit1 | .low => fun (n : Nat) => 2*n+1
  | .bit2 | .high => fun (n : Nat) => 2*n+2
  | .one => (0 : Nat)
  | .intOne => (1 : Int) | .intZero => (0 : Int)
  | .num => id
  | .natNum => Arithmetic.fromDigit
  | .toInt => Int.ofNat
  | .intNum => (Int.ofNat ∘ Arithmetic.fromDigit)
  | .intNeg => Int.neg
  | .ofNat => fun (n : Nat) => (n : ℝ)
  | .zeroR => (0 : ℝ) | .oneR => (1 : ℝ)
  | .frac => fun (n b : Int) => (n : ℝ) / (b : ℝ)
  | .neg => (Neg.neg : ℝ → ℝ) | .abs => (_root_.abs : ℝ → ℝ)
  | .min => (Min.min : ℝ → ℝ → ℝ) | .max => (Max.max : ℝ → ℝ → ℝ)
  | .choose => fun (b : Bool) x y => if b then x else y
  | .eqR => fun (x y : ℝ) => decide (x = y)
  | .eqZ => fun (x y : Int) => decide (x = y)
  | .not => Bool.not
  | .integerSqrt => fun (i : Int) => ⌊root isa (i : ℝ)⌋
  | .pow => fun (x : ℝ) (n : Nat) => x ^ n
  | .zpow => fun (x : ℝ) (n : Int) => x ^ n

def Symbol.image (isa : Bool) : (s : Symbol) → Image .unit s.ty
  | .prim .numeral => Option.map (fun (n : Nat) => Exact.rat (Arithmetic.fromDigit n))
  | .prim p => p.image .unit isa
  | .zeroN | .numZero => some (0 : Nat)
  | .bit1 | .low => Option.map (fun (n : Nat) => 2*n+1)
  | .bit2 | .high => Option.map (fun (n : Nat) => 2*n+2)
  | .one => some (0 : Nat)
  | .intOne => some (1 : Int) | .intZero => some (0 : Int)
  | .num => Option.map id
  | .natNum => Option.map Arithmetic.fromDigit
  | .toInt => Option.map Int.ofNat
  | .intNum => Option.map (Int.ofNat ∘ Arithmetic.fromDigit)
  | .intNeg => Option.map Int.neg
  | .ofNat => Option.map (fun (n : Nat) => Exact.rat n)
  | .zeroR => some (Exact.rat 0) | .oneR => some (Exact.rat 1)
  | .frac => both fun (n b : Int) => Exact.rat ((n : Rat) / (b : Rat))
  | .neg => onRat fun x => Exact.rat (-x)
  | .abs => onRat fun x => Exact.rat (_root_.abs x)
  | .min => onRats fun x y => Exact.rat (Min.min x y)
  | .max => onRats fun x y => Exact.rat (Max.max x y)
  | .choose => @conditional .unit R
  | .eqR => onRats Predicate.eqRat
  | .eqZ => both Predicate.eqInt
  | .not => Option.map Predicate.not
  | .integerSqrt => Option.map (integerRoot isa)
  | .pow => fun x => both (fun (q : Rat) (n : Nat) => Exact.rat (q ^ n)) (Exact.asRat x)
  | .zpow => fun x => both (fun (q : Rat) (n : Int) => Exact.rat (q ^ n)) (Exact.asRat x)

noncomputable def model (isa : Bool) : @Model (D .unit) F
  | _, .op s, δ => atEnv (s.run isa) δ

theorem closed_type (a : Ty 0) (σ : Fin 0 → Ty 0) : a.subst σ = a := by
  rw [show σ = Ty.param from Subsingleton.elim _ _, a.subst_id]

def nativeInputs (isa : Bool) : Refs .unit F
  | ⟨_, .op s, σ⟩ => cast (congrArg (Image .unit) (closed_type s.ty σ).symm) (s.image isa)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
