module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Lists
public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Constructors

/-! # Sign padding and optional construction from a nonempty bit list -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

variable (s : Representation.Shapes (D d)) (C : Ctors d s) (e : Exports (world d))

abbrev repeatKey := ["List", "replicate"]
abbrev Repeat := Agreement.Selected.RepeatAt d repeatKey
def copies (u : Repeat d) : Template d Γ (.arr .nat (.arr .bool bits)) :=
  inst d u.val (fun _ => .bool) rfl (@List.replicate Bool)
    ((tr (carriers d) _ _).symm.trans (heq_of_eq (congrFun u.property.2 _)))

def minusOne (x : Template d Γ .nat) := (op (.arithmetic .nat .minus)).ap2 x (nat 1)
def zero (x : Template d Γ .nat) : Template d Γ .bool :=
  letI : DecidableEq (val d .nat) := inferInstanceAs (DecidableEq Nat)
  (cmpNat d e .nat).ap2 x (nat 0)

abbrev padTy := Bodies.padTy
def padding (u : Repeat d) : T0 d padTy :=
  lam .nat (lam .bool (lam bits (((spine d padTy
    (lam .nat (lam .bool (lam bits (cond (zero d e (var 2)) nil
      (cons (var 4) (((var 3).snd.ap2 (minusOne d (var 2)) (var 1)).ap (var 3).fst))))))
    (lam .nat (lam .bool (lam bits (cond (zero d e (var 2)) nil ((copies d u).ap2 (var 2) (var 1))))))
    (var 0)).ap2 (var 2) (var 1)).ap (var 0))))

def fill (n : Nat) (b : Bool) (xs : Bs) := BitSeq.boolList n ⟨none, b, xs⟩

def padded (u : Known d padTy fill) : T0 d (.arr .nat (seq.arr bits)) :=
  let x := ((pull d s (Γ := (Ctx.push Fin.elim0 .nat).push seq)).ap (var 0)).snd
  lam .nat (lam seq (((use u).ap2 (var 1) x.fst).ap x.snd))

def toList := fun (n : Nat) (x : val d seq) => BitSeq.boolList n (s.iso.symm x)

abbrev parts := (bits (n := 0)).prod .bool
abbrev destTy := bits.arr (opt parts)
abbrev initTy := (bits (n := 0)).arr (.arr .bool (bits.arr parts))
def dest0 (xs : Bs) := xs.getLast?.map (xs.dropLast, ·)
def initial (ys : Bs) (b : Bool) (xs : Bs) :=
  (ys.reverse ++ (b :: xs).dropLast, (b :: xs).getLast (by simp))
def destImpl (xs : Bs) := option d s parts (dest0 xs)
abbrev Dest := Known d destTy (destImpl d s)
abbrev testF (a : Ty 0) (c : Fin 2) := s.maybeLaw.test Datatype.Adapter.anchor (params d a) 0 c
abbrev itemF (a : Ty 0) (x : val d (opt a)) : val d a :=
  s.maybeLaw.select Datatype.Adapter.anchor (params d a) 0 (1 : Fin 2) x (0 : Fin 1)
def makeE (l : Template d Γ (opt .nat)) (b : Template d Γ .bool) (xs : Template d Γ bits) :=
  ((ctor d s C).ap2 l b).ap xs
def makeV (l : val d (opt .nat)) (b : Bool) (xs : Bs) := s.iso ⟨(option d s .nat).symm l, b, xs⟩

def optionCase (x : Template d Γ (opt a)) (n : Template d Γ b)
    (f : Template d Γ a → Template d Γ b) :=
  cond ((test d s a 0).ap x) n (cond ((test d s a 1).ap x) (f ((item d s a).ap x)) n)
def optionCaseV (a : Ty 0) {B : Type} (x : val d (opt a)) (n : B) (f : val d a → B) :=
  if testF d s a 0 x then n else if testF d s a 1 x then f (itemF d s a x) else n

def initAux (r : rev d) : T0 d initTy :=
  lam bits (lam .bool (lam bits (((spine d initTy
    (lam bits (lam .bool (lam bits
      (((var 3).snd.ap2 (cons (var 1) (var 2)) (var 4)).ap (var 3).fst))))
    (lam bits (lam .bool (lam bits (((use r).ap (var 2)).pair (var 1)))))
    (var 0)).ap2 (var 2) (var 1)).ap (var 0))))

def isEmpty : Template d Γ (bits.arr .bool) := pat d .empty (fun _ => .bool) rfl (@List.isEmpty Bool) .rfl
def dest (q : Known d initTy initial) : T0 d destTy :=
  let x : Template d (Ctx.push Fin.elim0 bits) bits := var 0
  let p := (pat d .uncons (a := bits.arr signed) (fun _ => .bool) rfl (Pattern.Primitives.splitList false) .rfl).ap x
  let ne := (pat d .nonempty (a := bits.arr .bool) (fun _ => .bool) rfl (fun (xs : Bs) => !xs.isEmpty) .rfl).ap x
  let n := no d s C parts
  lam bits (cond ((isEmpty d).ap x) n (cond ne ((yes d s C parts).ap (((use q).ap2 nil p.fst).ap p.snd)) n))

abbrev len := Known d (bits.arr .nat) (@List.length Bool)
def packed (ds : Dest d s) (l : len d) : T0 d (bits.arr (opt seq)) :=
  let x : Template d (Ctx.push Fin.elim0 bits) bits := var 0
  lam bits (optionCase d s ((use ds).ap x) (no d s C seq) fun p =>
    (yes d s C seq).ap (makeE d s C ((yes d s C .nat).ap ((use l).ap x)) p.snd p.fst))

def packV (xs : Bs) := option d s seq ((BitSeq.fromBoolList xs).map s.iso)

def absence : T0 d ((opt seq).arr .bool) :=
  let x : Template d (Ctx.push Fin.elim0 (opt seq)) (opt seq) := var 0
  lam (opt seq) (cond ((test d s seq 1).ap x) (bool false) ((test d s seq 0).ap x))
def absenceV (x : val d (opt seq)) := ((option d s seq).symm x).isNone

def null : T0 d (bits.arr .bool) := lam bits ((isEmpty d).ap (var 0))

structure Packing : Type where
  pack : (fns d e).pack = packV d s
  null : (fns d e).null = List.isEmpty
  empty : (fns d e).empty = absenceV d s
  nothing : (fns d e).nothing = option d s .nat none

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
