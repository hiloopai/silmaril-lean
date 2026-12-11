module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Exact

/-! # Partial calculations in the rational subfield and at integer square roots -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core

def integerRoot (isa : Bool) : Int → Int :=
  if isa then Fields.integerRoot .isabelle () else Fields.integerRoot Standard.holNumbers (0 : Int)

def Exact.floor : Exact → Int
  | .rat q => ⌊q⌋
  | .sqrt isa i => integerRoot isa i

def Exact.asRat : Option Exact → Option Rat
  | some (.rat q) => some q
  | _ => none

def onRat {A} (f : Rat → A) (a : Option Exact) : Option A :=
  (Exact.asRat a).map f

def both {A B C} (f : A → B → C) (a : Option A) (b : Option B) : Option C := do
  return f (← a) (← b)

def onRats {A} (f : Rat → Rat → A) (a b : Option Exact) : Option A :=
  both f (Exact.asRat a) (Exact.asRat b)

def sqrt? (isa : Bool) (a : Option Exact) : Option Exact := do
  let q ← Exact.asRat a
  if q = Rat.ofInt q.num then some (.sqrt isa q.num) else none

def Prim.image (T : TypeModel) (isa : Bool) : (p : Prim) → Image T p.ty
  | .numeral => Option.map (fun (n : Nat) => Exact.rat n)
  | .integer => Option.map (fun (n : Int) => Exact.rat n)
  | .div => onRats fun x y => Exact.rat (x/y)
  | .sqrt => sqrt? isa
  | .floor => Option.map Exact.floor
  | .ceil => onRat (fun q => ⌈q⌉)
  | .arith f => onRats fun x y => Exact.rat (f.eval x y)
  | .test c => onRats (Predicate.test c)

def conditional {T a} (b : Option Predicate) (x y : Image T a) : Image T a :=
  match b with
  | none => (view T a).unknown
  | some p => if p.run then x else y

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
