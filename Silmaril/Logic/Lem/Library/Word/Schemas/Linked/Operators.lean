module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Thms
public import Silmaril.Logic.Lem.Library.Word.Bodies.Division

/-! # Typed templates for the arithmetic and comparisons in Word.lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a : Ty 0}
variable (s : Representation.Shapes (D d))

abbrev unaryInt := (int (n := 0)).arr int
abbrev binaryInt := Numbers.binary int
abbrev unarySeq := (seq : Ty 0).arr seq
abbrev binarySeq := Numbers.binary seq
abbrev powTy := Numbers.power seq
abbrev unaryKey := ["Word", "bitSeqArithUnaryOp"]
abbrev binaryKey := ["Word", "bitSeqArithBinOp"]
abbrev powerKey := ["Word", "bitSeqPow"]
abbrev conversions := [["Word", "integerFromBitSeq"], ["Word", "bitSeqFromInteger"]]

def lift₁ (f : Int → Int) (x : val d seq) := s.iso (BitSeq.unary f (s.iso.symm x))
def lift₂ (f : Int → Int → Int) (x y : val d seq) := s.iso (BitSeq.binary f (s.iso.symm x) (s.iso.symm y))
def raise (x : val d seq) (n : Nat) := lift₁ d s (· ^ n) x

/-- A ground export with its exact scheme, key and computed interpretation. -/
structure Named (k : Key) (a : Ty 0) (x : val d a) where
  symbol : Export (world d) k ⟨0, a⟩
  law : eval d (mono symbol) = x

variable {x : val d a} {k : Key}
def Named.known (v : Named d k a x) : Known d a x := ⟨mono v.symbol, v.law⟩
def identify? (k : Key) (keep : List Key) (u : T0 d a) (eq : u.closed = x) : Option (Named d k a x) := do
  let c ← lookup d k ⟨0, a⟩
  let ⟨h⟩ ← checked d keep (mono c) u eq
  return ⟨c, h⟩

abbrev Decoder := Known d (seq.arr int) (decodeV d s)
abbrev Encoder := Known d ((opt .nat).arr (int.arr seq)) (encodeV d s)
abbrev Unary := Named d unaryKey (unaryInt.arr unarySeq) (lift₁ d s)
abbrev Binary := Named d binaryKey (binaryInt.arr binarySeq) (lift₂ d s)
abbrev Power := Named d powerKey powTy (raise d s)

variable (rd : Decoder d s) (wr : Encoder d s) (C : Ctors d s)
def unary : T0 d (unaryInt.arr unarySeq) :=
  let x : Template d ((Ctx.push Fin.elim0 unaryInt).push seq) seq := var 0
  lam unaryInt (lam seq ((use wr).ap2 ((pull d s).ap x).fst ((var 1).ap ((use rd).ap x))))

def width (x y : Template d Γ (opt .nat)) : Template d Γ (opt .nat) :=
  let a := (item d s .nat).ap x
  let b := (item d s .nat).ap y
  let both := cond ((test d s .nat 1).ap x) ((test d s .nat 1).ap y) (bool false)
  cond both ((yes d s C .nat).ap (cond ((op (.comparison .nat .le)).ap2 b a) a b)) (no d s C .nat)

def widthV (x y : val d (opt .nat)) :=
  let a : Nat := itemF d s .nat x
  let b : Nat := itemF d s .nat y
  if (if testF d s .nat 1 x then testF d s .nat 1 y else false) then
    option d s .nat (some (if decide (b ≤ a) then a else b)) else option d s .nat none

def pick (x y : Template d Γ (opt .nat)) : Template d Γ (opt .nat) :=
  withValue d (width d s C x y) (fun ρ => widthV d s (x.run ρ) (y.run ρ)) rfl

def binary : T0 d (binaryInt.arr binarySeq) :=
  let getLen (x : Template d (((Ctx.push Fin.elim0 binaryInt).push seq).push seq) seq) := ((pull d s).ap x).fst
  lam binaryInt (lam seq (lam seq ((use wr).ap2 (pick d s C (getLen (var 1)) (getLen (var 0)))
    ((var 2).ap2 ((use rd).ap (var 1)) ((use rd).ap (var 0))))))

structure Lifts where
  unary : Unary d s
  binary : Binary d s

/-- Only HOL4 and Isabelle are admitted by the checker. Standard makes
one HOL4 choice of quotient and remainder at divisor zero. -/
abbrev profile : Surface.Target → Numbers.Profile
  | .hol => Standard.holNumbers
  | _ => .isabelle
abbrev powInt : Numbers.Op (rational d) := ⟨"Num", "integerPow", Numbers.power int, Int.pow⟩
abbrev divInt (z : Bodies.Division) : Numbers.Op (rational d) := z.entry _ (profile t)

theorem numbersFound (supported : t = .hol ∨ t = .isabelle) :
    d.prepared.numbers.lookup (powInt d).key = some (powInt d) ∧
    ∀ z, d.prepared.numbers.lookup (divInt d z).key = some (divInt d z) := by
  rcases supported with rfl | rfl <;> exact ⟨rfl, fun z => by cases z <;> rfl⟩

def power (u : Unary d s) (p : Known d (Numbers.power int) Int.pow) : T0 d powTy :=
  lam seq (lam .nat ((use (u.known d)).ap2 (lam int ((use p).ap2 (var 0) (var 1))) (var 1)))

/-- The binary operations returning a sequence in the arithmetic section. -/
inductive Op where
  | arith (op : Scalar.Arithmetic)
  | division (op : Bodies.Division)
  | min | max

def Op.name : Op → String
  | .arith a => "bitSeq" ++ a.suffix
  | .division z => z.name
  | .min => "bitSeqMin"
  | .max => "bitSeqMax"

def Op.integer (p : Numbers.Profile) : Op → Int → Int → Int
  | .arith a => a.eval
  | .division z => z.op p
  | .min => Min.min
  | .max => Max.max

abbrev Op.key (o : Op) := ["Word", o.name]
abbrev Method (o : Op) := Named d o.key binarySeq (lift₂ d s (o.integer (profile t)))

def limit (upper : Bool) : T0 d binaryInt :=
  let x : Template d ((Ctx.push Fin.elim0 int).push int) int := var 1
  let y : Template d ((Ctx.push Fin.elim0 int).push int) int := var 0
  let le := op (d := d) (Γ := (Ctx.push Fin.elim0 int).push int) (.comparison .integer .le)
  lam int (lam int (cond (if upper then le.ap2 y x else le.ap2 x y) x y))

def input {x : val d a} (p : T0 d a) (e : p.closed = x) : Known d a x := ⟨p.term, (p.law _).trans e⟩

def delegate (b : Binary d s) {f : Int → Int → Int} (p : Known d binaryInt f) : T0 d binarySeq :=
  let x : Template d ((Ctx.push Fin.elim0 seq).push seq) seq := var 1
  lam seq (lam seq (((use (b.known d)).ap2 (use p) x).ap (var 0)))

inductive Step where
  | negate | succ | pred

def Step.key : Step → Key
  | .negate => ["Word", "bitSeqNegate"]
  | .succ => ["Word", "bitSeqSucc"]
  | .pred => ["Word", "bitSeqPred"]

def Step.integer : Step → Int → Int
  | .negate => (- ·)
  | .succ => (· + 1)
  | .pred => (· - 1)

def stepInt : (o : Step) → Known d unaryInt o.integer
  | .negate => input d (op .integerNegate) rfl
  | .succ => input d (lam int (inc d (var 0))) rfl
  | .pred => input d (lam int ((op (.arithmetic .integer .minus)).ap2 (var 0) (num d 1))) rfl

def compareV (o : Scalar.Comparison) (x y : val d seq) := o.eval (s.iso.symm x).toInteger (s.iso.symm y).toInteger

def numeralV (x : Nat) := encodeV d s (option d s .nat none) (Int.ofNat x)

/-- All entries refer to symbols of the same development. -/
structure Methods where
  lifts : Lifts d s
  power : Power d s
  numeral : Named d ["Word", "bitSeqFromNumeral"] (Scalar.numeral.arr seq) (numeralV d s)
  binary : (o : Op) → Method d s o
  step : (o : Step) → Named d o.key unarySeq (lift₁ d s o.integer)
  test : (o : Scalar.Comparison) → Named d ["Word", "bitSeq" ++ o.suffix] (Basic.cmpTy seq) (compareV d s o)

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
