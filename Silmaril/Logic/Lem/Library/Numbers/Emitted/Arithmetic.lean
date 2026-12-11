module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Targets
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Fixed
public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Powers.Defs
public import Mathlib.Data.PNat.Equiv

/-! # Native names and operations observed in discrete numerical claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic

open Core Standard.VerifiedTargets.Emitted

abbrev bytes : Ty 0 := .list Scalar.char

inductive Domain where
  | naturals | integers | rationals | int32 | int64
  deriving DecidableEq, Repr

def domains : List Domain := [.naturals, .integers, .rationals, .int32, .int64]

def Domain.fixed : Domain → Bool
  | .int32 | .int64 => true
  | _ => false

inductive Kind where
  | num (d : Domain)
  | strings
  deriving DecidableEq, Repr

def kinds : List Kind := domains.map Kind.num ++ [.strings]

def Kind.ty : Kind → Ty 0
  | .num .naturals => .nat
  | .num .integers => Z
  | .num .rationals => Q
  | .num .int32 => FixedTypes.int32
  | .num .int64 => FixedTypes.int64
  | .strings => bytes

/-- Source int/integer and nat/natural remain separate nominal types. -/
def Kind.source (k : Kind) (alternate : Bool) : Ty 0 :=
  match k with
  | .num .naturals => if alternate then Scalar.natural else .nat
  | .num .integers => if alternate then Scalar.int else Z
  | .num .rationals => Q
  | .num .int32 => FixedTypes.int32
  | .num .int64 => FixedTypes.int64
  | .strings => Scalar.string

def Kind.carrier (k : Kind) := @Val 0 Native.D Fin.elim0 k.ty

instance (k : Kind) : DecidableEq k.carrier :=
  match k with
  | .num .naturals => inferInstanceAs (DecidableEq Nat)
  | .num .integers => inferInstanceAs (DecidableEq Int)
  | .num .rationals => inferInstanceAs (DecidableEq Rat)
  | .num .int32 => inferInstanceAs (DecidableEq (BitVec 32))
  | .num .int64 => inferInstanceAs (DecidableEq (BitVec 64))
  | .strings => inferInstanceAs (DecidableEq (List UInt8))

def Kind.view (k : Kind) (alternate : Bool) (T : TypeModel) :
    @Val 0 (Rational.types T) Fin.elim0 (k.source alternate) ≃ k.carrier := by
  rcases k with ⟨_|_|_|_|_⟩ | _ <;> cases alternate <;> exact Equiv.refl _

abbrev Entry := Op Native.D

/-- Isabelle's positive binary datatype has no zero constructor. Store
the predecessor of the denoted natural number in its existing carrier. -/
abbrev digit : Nat ≃ ℕ+ := Equiv.pnatEquivNat.symm

def fromDigit (n : Nat) : Nat := n + 1

def nativeValue (isa : Bool) : (o : Native.Op) → @Val 0 Native.D Fin.elim0 o.ty
  | .one => (0 : Nat)
  | .low => fun (n : Nat) => 2*n + 1
  | .high => fun (n : Nat) => 2*n + 2
  | .integer => fun (n : Nat) => Int.ofNat (fromDigit n)
  | o => Native.model isa 0 _ (.op o) Fin.elim0

theorem digit_nat (n : Nat) : (digit n : Nat) = fromDigit n := rfl
theorem digit_one : (digit (nativeValue true .one) : Nat) = 1 := rfl
theorem digit_low (n : Nat) : (digit (nativeValue true .low n) : Nat) = 2 * (digit n : Nat) := by
  change 2*n+1+1 = 2*(n+1); omega
theorem digit_high (n : Nat) : (digit (nativeValue true .high n) : Nat) = 2 * (digit n : Nat) + 1 := by
  change 2*n+2+1 = 2*(n+1)+1; omega
theorem digit_int (n : Nat) : nativeValue true .integer n = Int.ofNat (digit n : Nat) := rfl

def copied (isa : Bool) (e : Native.Op) : Entry :=
  let k := e.name isa
  ⟨k[0]!, k[1]!, e.ty, nativeValue isa e⟩

/-- Isabelle's Char constructor takes its least significant bit first. -/
def charBits (a b c d e f g h : Bool) : UInt8 :=
  ([a,b,c,d,e,f,g,h].foldr (fun x y => 2*y + x.toNat) (0 : Nat)).toUInt8

abbrev charTy := (.arr .bool (.arr .bool (.arr .bool (.arr .bool
  (.arr .bool (.arr .bool (.arr .bool (.arr .bool Scalar.char))))))) : Ty 0)

def strings (isa : Bool) : List Entry :=
  if isa then
    [⟨"List", "list.Cons", .arr Scalar.char (.arr bytes bytes), List.cons⟩,
     ⟨"List", "list.Nil", bytes, []⟩,
     ⟨"String", "char.Char", charTy, charBits⟩,
     ⟨"HOL", "If", .arr .bool (binary bytes), fun (b : Bool) x y => if b then x else y⟩,
     ⟨"HOL", "Let", .arr .nat (.arr (.arr .nat bytes) bytes), fun x f => f x⟩,
     ⟨"Lem_num_extra", "integerOfString", bytes.arr Z, Decimal.isabelle 0⟩]
  else
    [⟨"list", "CONS", .arr Scalar.char (.arr bytes bytes), List.cons⟩,
     ⟨"list", "NIL", bytes, []⟩,
     ⟨"string", "CHR", .arr .nat Scalar.char, UInt8.ofNat⟩,
     ⟨"bool", "COND", .arr .bool (binary bytes), fun (b : Bool) x y => if b then x else y⟩,
     ⟨"bool", "LET", .arr (.arr .nat bytes) (.arr .nat bytes), fun f x => f x⟩,
     ⟨"lem_num_extra", "integerOfString", bytes.arr Z, Decimal.hol⟩]

def operations (isa : Bool) : List Entry :=
  let profile := if isa then Profile.isabelle else Standard.holNumbers
  let pair := fun thy const isaThy isaConst (a : Ty 0) (v : @Val 0 Native.D Fin.elim0 a) =>
    if isa then (⟨isaThy,isaConst,a,v⟩ : Entry) else ⟨thy,const,a,v⟩
  let group := fun thy op name => pair thy op "Groups" (name ++ "_class." ++ name)
  let ring := fun thy op name => pair thy op "Rings" (name ++ "_class." ++ name)
  let order := fun thy op name => pair thy op "Orderings" ("ord_class." ++ name)
  let pow := fun thy op => pair thy op "Power" "power_class.power"
  ((Native.ops isa).filter (fun o => o != .eq)).map (copied isa) ++ strings isa ++ Fixed.operations isa ++
  [group "num" "0" "zero" .nat (0 : Nat),
   pair "num" "SUC" "Nat" "Suc" (.arr .nat .nat) Nat.succ,
   group "arithmetic" "+" "plus" (binary .nat) Nat.add,
   group "arithmetic" "-" "minus" (binary .nat) Nat.sub,
   group "arithmetic" "*" "times" (binary .nat) Nat.mul,
   ring "arithmetic" "DIV" "divide" (binary .nat) Nat.div,
   ring "arithmetic" "MOD" "modulo" (binary .nat) Nat.mod,
   pow "arithmetic" "EXP" (power .nat) Nat.pow,
   order "arithmetic" "MIN" "min" (binary .nat) (min : Nat → Nat → Nat),
   order "arithmetic" "MAX" "max" (binary .nat) (max : Nat → Nat → Nat),
   group "integer" "int_add" "plus" (binary Z) Int.add,
   group "integer" "int_sub" "minus" (binary Z) Int.sub,
   group "integer" "int_mul" "times" (binary Z) Int.mul,
   group "integer" "ABS" "abs" (Z.arr Z) (fun (i : Int) => Int.ofNat i.natAbs),
   ring "integer" "int_div" "divide" (binary Z) profile.quotient,
   ring "integer" "int_mod" "modulo" (binary Z) profile.remainder,
   pow "integer" "int_exp" (power Z) Int.pow,
   order "integer" "int_min" "min" (binary Z) (min : Int → Int → Int),
   order "integer" "int_max" "max" (binary Z) (max : Int → Int → Int),
   group "rat" "rat_add" "plus" (binary Q) (Scalar.Arithmetic.add.eval (α := Rat)),
   group "rat" "rat_sub" "minus" (binary Q) (Scalar.Arithmetic.minus.eval (α := Rat)),
   group "rat" "rat_mul" "times" (binary Q) (Scalar.Arithmetic.mult.eval (α := Rat)),
   pow "lem_num" "rationalPowNat" (power Q) (fun (q : Rat) (n : Nat) => q^n),
   pair "lem_num" "rationalPowInteger" "Lem_num" "rationalPowInteger" (Q.arr (Z.arr Q))
     (if isa then Powers.rational .isabelle () else Powers.rational Standard.holNumbers (0 : Rat))] ++
  if isa then
    [⟨"Nat", "semiring_1_class.of_nat", .arr .nat Z, Int.ofNat⟩,
     ⟨"Int", "nat", Z.arr .nat, Int.toNat⟩,
     ⟨"Num", "numeral_class.numeral", N.arr .nat, fromDigit⟩,
     ⟨"Groups", "one_class.one", .nat, (1 : Nat)⟩,
     ⟨"Groups", "zero_class.zero", Z, (0 : Int)⟩,
     ⟨"Groups", "abs_class.abs", Q.arr Q, (abs : Rat → Rat)⟩,
     ⟨"Groups", "uminus_class.uminus", Q.arr Q, (Neg.neg : Rat → Rat)⟩,
     ⟨"Orderings", "ord_class.min", binary Q, (min : Rat → Rat → Rat)⟩,
     ⟨"Orderings", "ord_class.max", binary Q, (max : Rat → Rat → Rat)⟩]
  else
    [⟨"prim_rec", "PRE", .arr .nat .nat, Nat.pred⟩,
     ⟨"integer", "Num", Z.arr .nat, Int.natAbs⟩,
     ⟨"combin", "I", Z.arr Z, id⟩,
     ⟨"rat", "rat_of_num", .arr .nat Q, fun (n : Nat) => Rat.ofInt (.ofNat n)⟩,
     ⟨"bool", "COND", .arr .bool (binary Q), fun (b : Bool) x y => if b then x else y⟩,
     ⟨"lem_basic_classes", "minByLessEqual", (comparison Q).arr (binary Q),
       fun (le : Rat → Rat → Bool) x y => if le x y then x else y⟩,
     ⟨"lem_basic_classes", "maxByLessEqual", (comparison Q).arr (binary Q),
       fun (le : Rat → Rat → Bool) x y => if le y x then x else y⟩]

abbrev cmpTy (k : Kind) := comparison k.ty
def Domain.test (k : Domain) (r : Scalar.Comparison) :
    (Kind.num k).carrier → (Kind.num k).carrier → Bool :=
  match k with
  | .naturals => r.eval (α := Nat)
  | .integers => r.eval (α := Int)
  | .rationals => r.eval (α := Rat)
  | .int32 => fun (x y : BitVec 32) => r.eval x.toInt y.toInt
  | .int64 => fun (x y : BitVec 64) => r.eval x.toInt y.toInt

def tests : List Scalar.Comparison := [.lt, .le, .gt, .ge]

/-- Only the outer operations inspected by the comparator need decidable
symbol identities. The operand interpreter also accepts functions. -/
inductive Head where
  | eq (k : Kind) | test (k : Domain) (r : Scalar.Comparison) | neg
  | casesHol | casesIsa
  deriving DecidableEq

abbrev stepTy := (Ty.arr .nat .bool : Ty 0)

abbrev Head.ty : Head → Ty 0
  | .eq k => cmpTy k
  | .test k _ => cmpTy (.num k)
  | .neg => .arr .bool .bool
  | .casesHol => .arr .nat (.arr .bool (stepTy.arr .bool))
  | .casesIsa => .arr .bool (stepTy.arr stepTy)

def Head.run (h : Head) : @Val _ Native.D Fin.elim0 h.ty :=
  match h with
  | .eq k => fun (x y : k.carrier) => decide (x = y)
  | .test k r => k.test r
  | .neg => Bool.not
  | .casesHol => fun n z s => Nat.casesOn (motive := fun _ => Bool) n z s
  | .casesIsa => fun z s n => Nat.casesOn (motive := fun _ => Bool) n z s

def Domain.holName (k : Domain) (r : Scalar.Comparison) : Elaboration.Key :=
  let name := fun lt le gt ge : String => match r with
    | .lt => lt | .le => le | .gt => gt | .ge => ge
  match k with
  | .naturals => [if r = .lt then "prim_rec" else "arithmetic", name "<" "<=" ">" ">="]
  | .integers => ["integer", name "int_lt" "int_le" "int_gt" "int_ge"]
  | .int32 | .int64 => ["words", name "word_lt" "word_le" "word_gt" "word_ge"]
  | .rationals => ["rat", name "rat_les" "rat_leq" "rat_gre" "rat_geq"]

def Head.key (isa : Bool) : Head → Elaboration.Key
  | .eq _ => if isa then ["HOL","eq"] else ["min","="]
  | .test k r =>
      if !isa then k.holName r
      else if k.fixed then ["Word", if r = .lt then "word_sless" else "word_sle"]
      else ["Orderings", if r = .lt then "ord_class.less" else "ord_class.less_eq"]
  | .neg => if isa then ["HOL","Not"] else ["bool","~"]
  | .casesHol => ["prim_rec","num_CASE"]
  | .casesIsa => ["Nat","nat.case_nat"]

def heads (isa : Bool) : List Head :=
  [.neg, if isa then .casesIsa else .casesHol] ++ kinds.map Head.eq ++
    domains.flatMap fun k => (if isa then [.lt,.le] else tests).map (Head.test k)

def F := (Ground.fragment Head.ty).sum (Ground.fragment (@Op.ty Native.D))

def headRef (h : Head) : Ref F 0 := (Ground.ref Head.ty h).map Hom.left

def head (h : Head) : Closed F h.ty :=
  (headRef h).term (by rcases h with ⟨⟨_|_|_|_|_⟩|_⟩ | ⟨_|_|_|_|_, _⟩ | _ | _ | _ <;> rfl)

abbrev equal (k : Kind) := head (.eq k)

def model : @Model Native.D F
  | _, .inl (.op h), δ => atEnv h.run δ
  | _, .inr (.op e), δ => e.run δ

def opRef (e : Entry) : Ref F 0 := (Ground.ref (@Op.ty Native.D) e).map Hom.right

def table (isa : Bool) : ImportsTable F where
  name r := match r.sym with
    | .inl x => (Ground.op x).key isa
    | .inr x => (Ground.op x).key
  instances := (heads isa).map headRef ++ (operations isa).map opRef

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
