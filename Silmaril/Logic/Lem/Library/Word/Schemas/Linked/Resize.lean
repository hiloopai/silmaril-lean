module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Sequences

/-! # Cleaning, resizing and integer conversion in the allocated carrier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

variable (s : Representation.Shapes (D d)) (C : Ctors d s) (e : Exports (world d))

abbrev takeTy := Ty.arr (n := 0) .nat (bits.arr bits)
abbrev appTy := (bits (n := 0)).arr (bits.arr bits)
def take (r : rev d) : T0 d takeTy :=
  let ty := bits.arr (.arr .nat (bits.arr lists))
  lam .nat (lam bits ((((spine d ty
    (lam bits (lam .nat (lam bits (cond ((op (.comparison .nat .le)).ap2 (var 1) (nat 0))
      (((use r).ap (var 2)).pair (var 0))
      (((var 3).snd.ap2 (cons (var 4) (var 2)) (minusOne d (var 1))).ap (var 3).fst)))))
    (lam bits (lam .nat (lam bits (((use r).ap (var 2)).pair nil))))
    (var 0)).ap2 nil (var 1)).ap (var 0)).fst))

def append : T0 d appTy :=
  lam bits ((spine d appTy
    (lam bits (lam bits (cons (var 3) ((var 2).snd.ap2 (var 2).fst (var 0)))))
    (lam bits (lam bits (var 0))) (var 0)).ap (var 0))

abbrev Take := Known d takeTy (@List.take Bool)
abbrev Append := Known d appTy (fun (xs ys : Bs) => xs ++ ys)
abbrev While := Known d mapping (@List.dropWhile Bool)
abbrev unary := Ctx.push Fin.elim0 seq
def clean (r : rev d) (w : While d) (k : Take d) : T0 d (seq.arr seq) :=
  let p := (pull d s (Γ := unary)).ap (var 0)
  let sign := ((pull d s (Γ := unary.push .bool)).ap (var 1)).snd.fst
  let same := lam .bool (cond sign (var 0) (cond (var 0) (bool false) (bool true)))
  let trim (xs : Template d unary bits) := (use r).ap ((use w).ap2 same ((use r).ap xs))
  let make (xs : Template d unary bits) := makeE d s C p.fst p.snd.fst (trim xs)
  lam seq (optionCase d s p.fst (make p.snd.snd) fun n => make ((use k).ap2 (minusOne d n) p.snd.snd))

def cleanV (x : val d seq) := s.iso (s.iso.symm x).clean

abbrev Clean := Known d (seq.arr seq) (cleanV d s)
abbrev sizeTy := (opt (Ty.nat (n := 0))).arr (seq.arr seq)
def shorter (x y : Template d Γ (opt .nat)) : Template d Γ (opt .nat) :=
  let none := no d s C .nat
  let a := (item d s .nat).ap x
  let new := (yes d s C .nat).ap a
  let both (c : Fin 2) := cond ((test d s .nat 1).ap x) ((test d s .nat c).ap y) (bool false)
  let lt := (op (.comparison .nat .lt)).ap2 a ((item d s .nat).ap y)
  cond ((test d s .nat 0).ap x) none (cond (both 0) new (cond (both 1) (cond lt new none) none))

def shorterV (x y : val d (opt .nat)) :=
  let none := option d s .nat none
  let a : Nat := itemF d s .nat x
  let b : Nat := itemF d s .nat y
  let new := option d s .nat (some a)
  if testF d s .nat 0 x then none else
  if (if testF d s .nat 1 x then testF d s .nat 0 y else false) then new else
  if (if testF d s .nat 1 x then testF d s .nat 1 y else false) then
    (if decide (a < b) then new else none) else none

def short (x y : Option Nat) := x.bind fun n => if y.any (· ≤ n) then none else some n

def sizeV (n : val d (opt .nat)) (x : val d seq) := s.iso (BitSeq.resize ((option d s .nat).symm n) (s.iso.symm x))
def resizeTail (n : val d (opt .nat)) (old : val d (opt .nat)) (b : Bool) (xs : Bs) (k : Nat) :=
  optionCaseV d s parts (destImpl d s ((xs ++ [b]).take k)) (makeV d s old b xs)
    fun z => cleanV d s (makeV d s n z.2 z.1)

/-- Factor the dependent interpretation at each nested match. The term is
unchanged. This avoids reducing the whole resize body to check each branch. -/
def withValue (u : Template d Γ a) (f : Local d Γ → val d a) (h : u.run = f) : Template d Γ a :=
  ⟨u.term, f, fun ρ => (u.law ρ).trans (congrFun h ρ)⟩
def shorten (x y : Template d Γ (opt .nat)) : Template d Γ (opt .nat) :=
  withValue d (shorter d s C x y) (fun ρ => shorterV d s (x.run ρ) (y.run ρ)) rfl

def cutTail (r : Clean d s) (take : Take d) (ap : Append d) (ds : Dest d s)
    (n old : Template d Γ (opt .nat)) (b : Template d Γ .bool) (xs : Template d Γ bits)
    (k : Template d Γ .nat) : Template d Γ seq :=
  let tail := (use ap).ap2 xs (cons b nil)
  let chop := optionCase d s ((use ds).ap ((use take).ap2 k tail)) (makeE d s C old b xs) fun z =>
      (use r).ap (makeE d s C n z.snd z.fst)
  withValue d chop (fun ρ => resizeTail d s (n.run ρ) (old.run ρ) (b.run ρ) (xs.run ρ) (k.run ρ)) rfl

def rowBody (n : val d (opt .nat)) (p : val d fields) :=
  optionCaseV d s .nat (shorterV d s n p.1) (makeV d s n p.2.1 p.2.2)
    (fun k => resizeTail d s n p.1 p.2.1 p.2.2 k)

def resizeCore (r : Clean d s) (take : Take d) (ap : Append d) (ds : Dest d s)
    (n : Template d Γ (opt .nat)) (p : Template d Γ fields) : Template d Γ seq :=
  let y := optionCase d s (shorten d s C n p.fst) (makeE d s C n p.snd.fst p.snd.snd)
    (cutTail d s C r take ap ds n p.fst p.snd.fst p.snd.snd)
  withValue d y (fun ρ => rowBody d s (n.run ρ) (p.run ρ)) rfl

def resize (r : Clean d s) (take : Take d) (ap : Append d) (ds : Dest d s) : T0 d sizeTy :=
  let ctx := (Ctx.push Fin.elim0 (opt .nat)).push seq
  let n : Template d ctx (opt .nat) := var 1
  let x : Template d ctx seq := var 0
  let p := (pull d s).ap ((use r).ap x)
  lam (opt .nat) (lam seq (resizeCore d s C r take ap ds n p))

def row (n : val d (opt .nat)) (x : val d seq) :=
  let p := payload d s (cleanV d s x)
  rowBody d s n p

abbrev Resize := Known d sizeTy (sizeV d s)
abbrev cleanKey := ["Word", "cleanBitSeq"]
abbrev sizeKey := ["Word", "resizeBitSeq"]
abbrev cleanDeps := [["List", "reverse"], ["List", "dropWhile"], ["List", "take"]]
abbrev sizeDeps := [cleanKey, ["List", "take"], ["List", "++"], ["List", "dest_init"]]

/-- Named exports and equations for every raw input, including zero width. -/
structure Sizes where
  cleanSym : Export (world d) cleanKey ⟨0, seq.arr seq⟩
  sizeSym : Export (world d) sizeKey ⟨0, sizeTy⟩
  cleanLaw : M d _ cleanSym.val Fin.elim0 = cleanV d s
  sizeLaw : M d _ sizeSym.val Fin.elim0 = sizeV d s

def Sizes.cleaned (u : Sizes d s) : Clean d s := ⟨mono u.cleanSym, u.cleanLaw⟩
def Sizes.resized (u : Sizes d s) : Resize d s := ⟨mono u.sizeSym, u.sizeLaw⟩

abbrev Read := Known d (signed.arr int) native.read
abbrev Write := Known d (int.arr signed) native.write
def decode (r : Read d) (cl : Clean d s) : T0 d (seq.arr int) :=
  let x : Template d unary seq := var 0
  let u := ((pull d s).ap ((use cl).ap x)).snd
  lam seq ((use r).ap (u.fst.pair u.snd))
def decodeV (x : val d seq) := (s.iso.symm x).toInteger

def encode (w : Write d) (rs : Resize d s) : T0 d ((opt .nat).arr (int.arr seq)) :=
  let x : Template d ((Ctx.push Fin.elim0 (opt .nat)).push int) int := var 0
  let u := (use w).ap x
  lam (opt .nat) (lam int ((use rs).ap2 (var 1) (makeE d s C (no d s C .nat) u.fst u.snd)))
def encodeV (l : val d (opt .nat)) (i : Int) := s.iso (BitSeq.fromInteger ((option d s .nat).symm l) i)

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
