module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Discrete

/-! # Identify the mathematical real primitives of a complete Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core

abbrev R : Ty 0 := Fields.ty
abbrev D (T : TypeModel) := Rational.types (Standard.realBase T)
abbrev V (T : TypeModel) (a : Ty 0) := @Val 0 (D T) Fin.elim0 a

inductive Prim where
  | numeral | integer | div | sqrt | floor | ceil
  | arith (f : Scalar.Arithmetic)
  | test (c : Scalar.Comparison)
  deriving DecidableEq

def prims : List Prim :=
  [.numeral,.integer,.div,.sqrt,.floor,.ceil] ++
    [Scalar.Arithmetic.add,.minus,.mult].map Prim.arith ++ Arithmetic.tests.map Prim.test

def Prim.name (p : Prim) := "real" ++ match p with
  | .numeral => "FromNumeral" | .integer => "FromInteger"
  | .div => "Div" | .sqrt => "Sqrt" | .floor => "Floor" | .ceil => "Ceiling"
  | .arith f => f.suffix | .test c => c.suffix

abbrev Prim.ty : Prim → Ty 0
  | .numeral => N.arr R
  | .integer => Z.arr R
  | .div | .arith _ => binary R
  | .sqrt => R.arr R
  | .floor | .ceil => R.arr Z
  | .test _ => comparison R

noncomputable def root (isa : Bool) : ℝ → ℝ :=
  if isa then Fields.sqrt .isabelle () else Fields.sqrt Standard.holNumbers (0 : ℝ)

noncomputable def Prim.run (T : TypeModel) (isa : Bool) : (p : Prim) → V T p.ty
  | .numeral => fun (n : Nat) => (n : ℝ)
  | .integer => fun (i : Int) => (i : ℝ)
  | .div => fun (x y : ℝ) => x / y
  | .sqrt => root isa
  | .floor => fun (x : ℝ) => ⌊x⌋
  | .ceil => fun (x : ℝ) => ⌈x⌉
  | .arith f => f.eval (α := ℝ)
  | .test c => c.eval (α := ℝ)

variable {t ss} (d : Standard.Linked t ss)

theorem types : d.development.world.types = D d.prepared.types :=
  d.development.files.extension.types_eq.trans d.prepared.realTypes.symm

abbrev source {a} (v : Closed d.development.world.frag a) :=
  @Term.value _ (D d.prepared.types) _ _ (d.development.world.runtimeAt (types d)) v Fin.elim0

structure Binding (p : Prim) where
  sym : d.development.world.frag.Const ⟨0,p.ty⟩
  on : Adapter.prover t
  reals : d.prepared.reals?.isSome
  job : Agreement.provided d ["Num",p.name]
  found : d.development.world.lookup ["Num",p.name] = some ⟨_,sym⟩

def binding? (p : Prim) : Option (Binding d p) := do
  let k := ["Num",p.name]
  let x ← Shallow.value? d.development k ⟨0,p.ty⟩
  if h : Adapter.prover t ∧ d.prepared.reals?.isSome ∧ Agreement.provided d k ∧ x.key = k then
    return ⟨x.symbol,h.1,h.2.1,h.2.2.1,(congrArg _ h.2.2.2.symm).trans x.found⟩
  else none

variable {d}
abbrev Binding.term {p} (b : Binding d p) : Closed d.development.world.frag p.ty :=
  Indreln.Binders.global b.sym

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
