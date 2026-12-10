module

public import Silmaril.Logic.Lem.Library.Scalar.Thms

/-! # Unbounded monomorphic operations from Num and Num_extra -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core Elaboration

/-- HOL4 specifies signed quotient and remainder only at nonzero divisors.
One pair of functions is shared by all source names for those constants. -/
inductive Profile where
  | hol (divZero modZero : Int → Int)
  | isabelle

def Profile.target : Profile → Surface.Target
  | .hol .. => .hol
  | .isabelle => .isabelle

def Profile.quotient : Profile → Int → Int → Int
  | .hol q _ => fun x y => if y = 0 then q x else x.fdiv y
  | .isabelle => Int.fdiv

def Profile.remainder : Profile → Int → Int → Int
  | .hol _ r => fun x y => if y = 0 then r x else x.fmod y
  | .isabelle => Int.fmod

/-- HOL4 ASCIInumbers.UNHEX. Decimal conversion further reduces each
digit modulo ten, including the hexadecimal letters. -/
def unhex (c : UInt8) : Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then n - 48
  else if 97 ≤ n ∧ n ≤ 102 then 10 + n - 97
  else if 65 ≤ n ∧ n ≤ 70 then 10 + n - 65
  else 0

def toNum (s : List UInt8) : Nat :=
  s.foldl (fun n c => unhex c % 10 + 10 * n) 0

def atEnv {D : TypeModel} {a : Ty 0} (v : @Val _ D Fin.elim0 a) (δ : TyEnv 0) : @Val _ D δ a :=
  cast (congrArg (fun ξ => @Val _ D ξ a) (funext fun i => i.elim0)) v

/-- An optional certificate on the actual value. Existing operations
without a certificate remain opaque, even under a familiar key. -/
class Known (D : TypeModel) (a : Ty 0) (v : (δ : TyEnv 0) → @Val _ D δ a) where
  observation : Observation ⟨0, a⟩ v

instance (priority := low) {D a v} : Known D a v := ⟨.opaque⟩

instance {D} : Known D (.arr .nat (.arr .nat .nat)) (atEnv Nat.div) :=
  ⟨.quotient .nat rfl rfl fun _ => cast_heq _ _⟩

instance {base} : Known (Scalar.types base) (.arr Scalar.natural (.arr Scalar.natural Scalar.natural)) (atEnv Nat.div) :=
  ⟨.quotient Scalar.natural rfl rfl fun _ => cast_heq _ _⟩

/-- A closed source type and its family of values. Membership in the
target catalogue is checked separately, before publishing any name. -/
structure Op (D : TypeModel) where
  owner : String
  name : String
  ty : Ty 0
  value : @Val 0 D Fin.elim0 ty
  [known : Known D ty (atEnv value)]

def Op.run {D} (e : Op D) (δ : TyEnv 0) : @Val _ D δ e.ty :=
  atEnv e.value δ

def Op.key {D} (e : Op D) : Key := [e.owner, e.name]
abbrev Op.scheme {D} (e : Op D) : Scheme := ⟨0, e.ty⟩
def Op.publication {D} (e : Op D) : Publication := {values := [e.name]}

abbrev binary (a : Ty 0) := Ty.arr a (.arr a a)
abbrev power (a : Ty 0) := Ty.arr a (.arr .nat a)

open Scalar (natural int integer)

def integral (p : Profile) (base : TypeModel) : List (Op (Scalar.types base)) :=
  [⟨"Num", "natDiv", binary .nat, Nat.div⟩,
   ⟨"Num", "natMod", binary .nat, Nat.mod⟩,
   ⟨"Num", "natPow", power .nat, Nat.pow⟩,
   ⟨"Num", "naturalDiv", binary natural, Nat.div⟩,
   ⟨"Num", "naturalMod", binary natural, Nat.mod⟩,
   ⟨"Num", "naturalPow", power natural, Nat.pow⟩,
   ⟨"Num", "intDiv", binary int, p.quotient⟩,
   ⟨"Num", "intMod", binary int, p.remainder⟩,
   ⟨"Num", "intPow", power int, Int.pow⟩,
   ⟨"Num", "intAbs", .arr int int, fun (x : Int) => Int.ofNat x.natAbs⟩,
   ⟨"Num", "integerDiv", binary integer, p.quotient⟩,
   ⟨"Num", "integerMod", binary integer, p.remainder⟩,
   ⟨"Num", "integerPow", power integer, Int.pow⟩,
   ⟨"Num", "integerAbs", .arr integer integer, fun (x : Int) => Int.ofNat x.natAbs⟩,
   ⟨"Num", "integerFromNat", .arr .nat integer, Int.ofNat⟩,
   ⟨"Num", "integerFromInt", .arr int integer, id⟩,
   ⟨"Num", "integerFromNatural", .arr natural integer, Int.ofNat⟩,
   ⟨"Num", "naturalFromNat", .arr .nat natural, id⟩,
   ⟨"Num", "naturalFromInteger", .arr integer natural, Int.natAbs⟩,
   ⟨"Num", "intFromInteger", .arr integer int, id⟩,
   ⟨"Num", "intFromNat", .arr .nat int, Int.ofNat⟩,
   ⟨"Num", "natFromNatural", .arr natural .nat, id⟩,
   ⟨"Num", "natFromInt", .arr int .nat, Int.natAbs⟩]

/-- Both HOL4 remainder names denote the same constant. None of these
four specifications has an Isabelle representation or definition. -/
def extra (p : Profile) (base : TypeModel) : List (Op (Scalar.types base)) :=
  match p with
  | .isabelle => []
  | .hol .. =>
    [⟨"Num_extra", "naturalOfString", .arr Scalar.string natural, toNum⟩,
     ⟨"Num_extra", "integerDiv_t", binary integer, p.quotient⟩,
     ⟨"Num_extra", "integerRem_t", binary integer, p.remainder⟩,
     ⟨"Num_extra", "integerRem_f", binary integer, p.remainder⟩]

end Silmaril.Logic.Lem.Library.Numbers
