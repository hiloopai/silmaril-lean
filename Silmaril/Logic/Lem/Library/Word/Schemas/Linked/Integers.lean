module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Lists

/-! # Signed integer conversions and the installed digit recurrence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

def sign (v : Bool) : Template d Γ pred :=
  pat d (.boolEq v) Fin.elim0 rfl (fun (x : Bool) => decide (x = v)) .rfl

def complement : Template d Γ pred := lam .bool (cond (var 0) (bool false) (bool true))
def num (n : Nat) : Template d Γ int := (op (.fromNumeral .integer)).ap (numeral n)
def inc (x : Template d Γ int) := (op (.arithmetic .integer .add)).ap2 x (num d 1)
def negative (x : Template d Γ int) := (op .integerNegate).ap (inc d x)

abbrev accTy := (int (n := 0)).arr (bits.arr int)
def accumulator : T0 d accTy :=
  let arm (plus : Bool) : Template d (((Ctx.push Fin.elim0 int).push bits).push .bool |>.push (Spine accTy)) accTy :=
    lam int (lam bits (
      let x := (op (.arithmetic .integer .mult)).ap2 (var 1) (num d 2)
      (var 2).snd.ap2 (if plus then inc d x else x) (var 2).fst))
  lam int (lam bits ((spine d accTy
    (cond ((sign d true).ap (var 1)) (arm true) (cond ((sign d false).ap (var 1)) (arm false) (arm true)))
    (lam int (lam bits (var 1))) (var 0)).ap2 (var 1) (var 0)))

abbrev acc (i : Int) (xs : Bs) := xs.foldl (fun n b => n * 2 + b.toInt) i

def reading (a : Known d accTy acc) (m : mapper d) (r : rev d) : T0 d (signed.arr int) :=
  let read (xs : Template d (Ctx.push Fin.elim0 signed) bits) := (use a).ap2 (num d 0) ((use r).ap xs)
  lam signed (cond (var 0).fst (negative d (read ((use m).ap2 (complement d) (var 0).snd))) (read (var 0).snd))

abbrev natural : Ty 0 := Scalar.natural
abbrev bin := natural.arr (natural.arr natural)
abbrev rational := Numbers.Rational.types d.prepared.types
abbrev div : Numbers.Op (rational d) := ⟨"Num", "naturalDiv", bin, Nat.div⟩
abbrev mod : Numbers.Op (rational d) := ⟨"Num", "naturalMod", bin, Nat.mod⟩
abbrev mag : Numbers.Op (rational d) := ⟨"Num", "naturalFromInteger", int.arr natural, Int.natAbs⟩

theorem imported (h : t = .hol ∨ t = .isabelle) :
    d.prepared.numbers.lookup (div d).key = some (div d) ∧
    d.prepared.numbers.lookup (mod d).key = some (mod d) ∧
    d.prepared.numbers.lookup (mag d).key = some (mag d) := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

def count (i : Nat) : Template d Γ natural := (op (.fromNumeral .natural)).ap (numeral i)
abbrev dig := Agreement.Selected.Digits.ty
/-- Keep the recursive argument free. The checker compares the installed
functional and uses uniqueness, without unrolling to a fixed depth. -/
def digitsStep (e : Exports (world d)) (r : rev d) (q : Known d bin Nat.div) (p : Known d bin Nat.mod) :
    T0 d (dig.arr dig) :=
  letI : DecidableEq (val d natural) := inferInstanceAs (DecidableEq Nat)
  lam dig (lam bits (lam natural
    (cond ((op (.comparison .natural .gt)).ap2 (var 0) (count d 0))
      ((var 2).ap2 (cons ((cmpNat d e natural).ap2 ((use p).ap2 (var 0) (count d 2)) (count d 1)) (var 1))
        ((use q).ap2 (var 0) (count d 2)))
      ((use r).ap (var 1)))))

def digitFn (xs : Bs) (n : Nat) := xs.reverse ++ BitSeq.digits n

def writing (u : Known d dig digitFn) (v : Known d (int.arr natural) Int.natAbs) (m : mapper d) :
    T0 d (int.arr signed) :=
  let f (x : Template d (Ctx.push Fin.elim0 int) int) := (use u).ap2 nil ((use v).ap x)
  lam int (cond ((op (.comparison .integer .lt)).ap2 (var 0) (num d 0))
    ((bool true).pair ((use m).ap2 (complement d) (f (negative d (var 0)))))
    ((bool false).pair (f (var 0))))

variable (e : Exports (world d))

structure Integers : Type where
  read : (fns d e).read = native.read
  write : (fns d e).write = native.write

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
