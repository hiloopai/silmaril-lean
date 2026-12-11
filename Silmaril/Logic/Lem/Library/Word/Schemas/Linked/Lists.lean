module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Defs

/-! # Boolean specializations of the list functions used by Word -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

def length : T0 d (bits.arr .nat) :=
  lam bits ((spine d (bits.arr .nat)
    (lam bits ((op (.arithmetic .nat .add)).ap2 ((var 1).snd.ap (var 1).fst) (nat 1)))
    (lam bits (nat 0)) (var 0)).ap (var 0))
def reverse : T0 d (bits.arr bits) :=
  lam bits ((spine d (bits.arr (bits.arr bits))
    (lam bits (lam bits ((var 2).snd.ap2 (var 2).fst (cons (var 3) (var 0)))))
    (lam bits (lam bits (var 0))) (var 0)).ap2 (var 0) nil)

abbrev pred : Ty 0 := .arr .bool .bool
abbrev lists := (bits (n := 0)).prod bits
abbrev mapping := pred.arr (bits.arr bits)
abbrev mapTR := bits.arr mapping
abbrev rev := Known d (bits.arr bits) (@List.reverse Bool)

def skip (r : rev d) : T0 d mapping :=
  let ty := pred.arr (bits.arr (bits.arr lists))
  lam pred (lam bits ((((spine d ty
    (lam pred (lam bits (lam bits (cond ((var 2).ap (var 4))
      (((var 3).snd.ap2 (var 2) (var 3).fst).ap (cons (var 4) (var 0)))
      (((use r).ap (var 0)).pair (cons (var 4) (var 3).fst))))))
    (lam pred (lam bits (lam bits (((use r).ap (var 0)).pair nil))))
    (var 0)).ap2 (var 1) (var 0)).ap nil).snd))

def mapTail (r : rev d) : T0 d mapTR :=
  lam bits (lam pred (lam bits (((spine d mapTR
    (lam bits (lam pred (lam bits
      (((var 3).snd.ap2 (cons ((var 1).ap (var 4)) (var 2)) (var 1)).ap (var 3).fst))))
    (lam bits (lam pred (lam bits ((use r).ap (var 2)))))
    (var 0)).ap2 (var 2) (var 1)).ap (var 0))))

abbrev tail := Known d mapTR (fun (ys : Bs) (f : Bool → Bool) (xs : Bs) => ys.reverse ++ xs.map f)
/-- The release switches to the tail-recursive helper at a depth of 5000. -/
def mapped (tr : tail d) : T0 d mapping :=
  let ty := pred.arr (bits.arr (.arr .nat bits))
  lam pred (lam bits (((spine d ty
    (lam pred (lam bits (lam .nat (cons ((var 2).ap (var 4))
      (cond ((op (.comparison .nat .lt)).ap2 (var 0) (nat 5000))
        (((var 3).snd.ap2 (var 2) (var 3).fst).ap ((op (.arithmetic .nat .add)).ap2 (var 0) (nat 1)))
        (((use tr).ap2 nil (var 2)).ap (var 3).fst))))))
    (lam pred (lam bits (lam .nat nil)))
    (var 0)).ap2 (var 1) (var 0)).ap (nat 0)))

abbrev Fn := Bool → Bool

abbrev mapper := Known d mapping (@List.map Bool Bool)
variable (e : Exports (world d))
structure Lists where
  length : (fns d e).length = List.length
  reverse : (fns d e).rev = List.reverse
  skip : (fns d e).skip = List.dropWhile
  map : mapper d

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
