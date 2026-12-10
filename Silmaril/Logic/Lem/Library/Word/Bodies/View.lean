module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Constructor views at the literal checker's empty substitution -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Representation Silmaril.Logic.Lem.Datatype
open Silmaril.Logic.Lem.Datatype.Adapter (anchor)

variable {base} (s : Shapes (Scalar.types base))

abbrev Den (base : TypeModel) (a : Ty 0) := @Val _ (Scalar.types base) empty a
abbrev params (base : TypeModel) (a : Ty 0) : TyEnv 1 := fun _ => @Ty.denote _ (Scalar.types base) empty a

def optionAt (ν : Sizes 0) (δ : TyEnv 1) :
    Option (δ 0).carrier ≃ @Val 1 (Scalar.types base) δ ((Structural.Maybe.header s.prior).self ν 0) :=
  (Structural.Maybe.view s.maybeLaw δ).symm.trans
    (Equiv.cast (congrArg (fun v => @Val 1 (Scalar.types base) δ ((Structural.Maybe.header s.prior).self v 0))
      (Subsingleton.elim Fin.elim0 ν)))

def option (a : Ty 0) : Option (Den base a) ≃ Den base (opt a) :=
  optionAt s anchor (params base a)

def isoAt (δ : TyEnv 0) : BitSeq ≃ @Val 0 (Scalar.types base) δ bitSequence :=
  s.iso.trans (Equiv.cast (congrArg (fun d => @Val 0 (Scalar.types base) d bitSequence)
    (Subsingleton.elim Fin.elim0 δ)))

def iso : BitSeq ≃ Den base seq := isoAt s empty

def readFields (x : Den base seq) : Den base (opt .nat) × Bool × List Bool :=
  Payload.encode empty _ (s.sequenceLaw.select anchor empty (0 : Fin 1) (0 : Fin 1) x)
def hit (x : Den base seq) :=
  if s.sequenceLaw.test anchor empty (0 : Fin 1) (0 : Fin 1) x then true else false
def make : Den base (opt .nat) → Bool → List Bool → Den base seq :=
  s.sequenceLaw.evalOp empty (.ctor (G := sg s) (ν := anchor) (i := (0 : Fin 1)) (c := (0 : Fin 1)))

def get (a : Ty 0) (x : Den base (opt a)) : Den base a :=
  s.maybeLaw.select anchor (params base a) 0 (1 : Fin 2) x (0 : Fin 1)

def test (a : Ty 0) (c : Fin 2) (x : Den base (opt a)) :=
  if s.maybeLaw.test anchor (params base a) 0 c x then true else false

def nothing (a : Ty 0) : Den base (opt a) :=
  s.maybeLaw.evalOp (params base a) (.ctor (G := mg s) (ν := anchor) (i := (0 : Fin 1)) (c := (0 : Fin 2)))

def just (a : Ty 0) : Den base a → Den base (opt a) :=
  s.maybeLaw.evalOp (params base a) (.ctor (G := mg s) (ν := anchor) (i := (0 : Fin 1)) (c := (1 : Fin 2)))

end Silmaril.Logic.Lem.Library.Word.Bodies
