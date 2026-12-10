module

public import Silmaril.Logic.Lem.Library.Scalar.Thms
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Numeral and offset operations at the nominal Num.natural type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.NominalNat
open Core Library
open Scalar (natural)

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (D : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base)))
  {n d : Nat} {Γ : Ctx n d}

def scalar (k : Nat) : Term Scalar.fragment Γ natural :=
  .app (Scalar.External.fromNumeral .natural).term (Scalar.payload k)

def comparison : Term Scalar.fragment Γ (.arr natural (.arr natural .bool)) :=
  (Scalar.External.comparison .natural .le).term

def minus : Term Scalar.fragment Γ (.arr natural (.arr natural natural)) :=
  (Scalar.External.arithmetic .natural .minus).term

def plus (k : Nat) : Closed Scalar.fragment (.arr natural (natural : Ty n)) :=
  .lam (.app (.app (Scalar.External.arithmetic .natural .add).term (.var 0)) (scalar k))

def numeral (k : Nat) : Term F Γ natural :=
  letI := Scalar.types base
  (scalar k).map S.hom

def le (x y : Term F Γ natural) : Term F Γ .bool :=
  letI := Scalar.types base
  .app (.app (comparison.map S.hom) x) y

def equal (k : Nat) (u : Term F Γ natural) : Term F Γ .bool :=
  letI := Scalar.types base
  branch D (le S (numeral S k) u) (le S u (numeral S k)) (.bool false)

def subtract (k : Nat) (u : Term F Γ natural) : Term F Γ natural :=
  letI := Scalar.types base
  .app (.app (minus.map S.hom) u) (numeral S k)

/-- Introduction form for the decomposition of x as y + k. -/
def add (k : Nat) : Closed F (.arr natural (natural : Ty n)) :=
  letI := Scalar.types base
  (plus k).map S.hom

/-- The observation required for unary coverage up to the ordinary limit. -/
def Observed (base : TypeModel) (O : @Observations (Scalar.types base)) : Prop :=
  ∀ {n} (δ : TyEnv n) (x : Nat), @observe (Scalar.types base) O n δ natural x = Bits.nat x

end Silmaril.Logic.Lem.Pattern.NominalNat
