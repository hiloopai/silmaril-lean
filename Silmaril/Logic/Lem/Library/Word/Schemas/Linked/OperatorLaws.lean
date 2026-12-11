module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
public import Silmaril.Logic.Lem.Library.Word.Bodies.DivisionLaws
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Operators

/-! # Checked arithmetic exports and comparisons in the two target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a : Ty 0}
variable (s : Representation.Shapes (D d))

variable {k : Key} {x : val d a}

def lifts? (C : Ctors d s) (rd : Decoder d s) (wr : Encoder d s) : Option (Lifts d s) := do
  let u ← identify? d unaryKey conversions (unary d s rd wr) (by exact Proofs.unary_eq d s rd wr)
  let b ← identify? d binaryKey conversions (binary d s rd wr C) (by exact Proofs.binary_eq d s rd wr C)
  return ⟨u, b⟩

def integer? (supported : t = .hol ∨ t = .isabelle) : (o : Op) → Option (Known d binaryInt (o.integer (profile t)))
  | .arith a => some (input d (op (.arithmetic .integer a)) rfl)
  | .division z => import? d (divInt d z) ((numbersFound d supported).2 z) (z.op (profile t)) .rfl
  | .min => some (input d (limit d false) (by exact Proofs.limit_min d))
  | .max => some (input d (limit d true) (by exact Proofs.limit_max d))

def method? (b : Binary d s) (o : Op) : Option (Method d s o) := do
  let ⟨ok⟩ ← target? t
  let p ← integer? d ok o
  identify? d o.key [binaryKey, ["Num", "integerDiv"], ["Num", "integerMod"]] (delegate d s b p) rfl

def power? (u : Unary d s) : Option (Power d s) := do
  let ⟨ok⟩ ← target? t
  let p ← import? d (powInt d) (numbersFound d ok).1 Int.pow .rfl
  identify? d powerKey [unaryKey, (powInt d).key] (power d s u p) rfl

def step? (u : Unary d s) (o : Step) : Option (Named d o.key unarySeq (lift₁ d s o.integer)) :=
  let x : Template d (Ctx.push Fin.elim0 seq) seq := var 0
  identify? d o.key [unaryKey] (lam seq ((use (u.known d)).ap2 (use (stepInt d o)) x)) rfl

def compare? (rd : Decoder d s) (o : Scalar.Comparison) :
    Option (Named d ["Word", "bitSeq" ++ o.suffix] (Basic.cmpTy seq) (compareV d s o)) :=
  let x : Template d ((Ctx.push Fin.elim0 seq).push seq) seq := var 1
  let p : T0 d (Basic.cmpTy seq) :=
    lam seq (lam seq ((op (.comparison .integer o)).ap2 ((use rd).ap x) ((use rd).ap (var 0))))
  identify? d _ conversions p rfl

def fromNumeral? (wr : Encoder d s) (C : Ctors d s) :
    Option (Named d ["Word", "bitSeqFromNumeral"] (Scalar.numeral.arr seq) (numeralV d s)) :=
  let p : T0 d (Scalar.numeral.arr seq) :=
    lam Scalar.numeral ((use wr).ap2 (no d s C .nat) ((op (.fromNumeral .integer)).ap (var 0)))
  identify? d _ conversions p rfl

/-- Keep certified dependencies opaque during reduction. Check each
alias against its own typed method, including the scalar it selects. -/
def check? (c : Certificate d) : Option (Methods d c.shapes) := do
  let s := c.shapes
  let C ← ctors? d s
  let rd : Decoder d s := ⟨mono c.exports.decode, by exact (Proofs.conversions_eq d s c.exports c.valid).1⟩
  let wr : Encoder d s := ⟨mono c.exports.encode, by exact (Proofs.conversions_eq d s c.exports c.valid).2⟩
  let v ← lifts? d s C rd wr
  let add ← method? d s v.binary (.arith .add)
  let sub ← method? d s v.binary (.arith .minus)
  let mul ← method? d s v.binary (.arith .mult)
  let min ← method? d s v.binary .min
  let max ← method? d s v.binary .max
  let q ← method? d s v.binary (.division .quot)
  let r ← method? d s v.binary (.division .rem)
  let neg ← step? d s v.unary .negate
  let succ ← step? d s v.unary .succ
  let pred ← step? d s v.unary .pred
  let lt ← compare? d s rd .lt
  let le ← compare? d s rd .le
  let gt ← compare? d s rd .gt
  let ge ← compare? d s rd .ge
  return {
    lifts := v
    power := ← power? d s v.unary
    numeral := ← fromNumeral? d s wr C
    binary := fun
      | .arith .add => add | .arith .minus => sub | .arith .mult => mul
      | .min => min | .max => max | .division .quot => q | .division .rem => r
    step := fun | .negate => neg | .succ => succ | .pred => pred
    test := fun | .lt => lt | .le => le | .gt => gt | .ge => ge }

variable {d s}
noncomputable def Named.hol4 (u : Named d k a x) (V : HOL4.FromLem.Family.Vocabulary 0) :=
  letI := D d
  HOL4.FromLem.Family.read V (mono u.symbol) (String.intercalate "." k) (M d) Fin.elim0

noncomputable def Named.isabelle (u : Named d k a x) :=
  letI := D d
  (ToIsabelle.nativeEquiv (D d) Fin.elim0 a).symm
    (ToIsabelle.value (ToIsabelle.encodeTable (M d)) (mono u.symbol) Fin.elim0)

theorem Named.hol4_eq (u : Named d k a x) (V) : u.hol4 V = x := by
  erw [Named.hol4, HOL4.FromLem.Family.read_eq]; exact u.law

theorem Named.isabelle_eq (u : Named d k a x) : u.isabelle = x := by
  erw [Named.isabelle, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
  exact u.law

variable (e : Methods d s)

theorem unary_compiled (f : Int → Int) (b : BitSeq) :
    s.iso.symm (eval d (mono e.lifts.unary.symbol) f (s.iso b)) =
      (Bodies.iso s).symm (Bodies.unary s t f (Bodies.iso s b)) := by
  rw [Bodies.unary_eq, e.lifts.unary.law]; simp only [lift₁, Equiv.symm_apply_apply]

theorem binary_compiled (f : Int → Int → Int) (b c : BitSeq) :
    s.iso.symm (eval d (mono e.lifts.binary.symbol) f (s.iso b) (s.iso c)) =
      (Bodies.iso s).symm (Bodies.binary s t f (Bodies.iso s b) (Bodies.iso s c)) := by
  rw [Bodies.binary_eq, e.lifts.binary.law]; simp only [lift₂, Equiv.symm_apply_apply]

def Methods.raised (b : BitSeq) (n : Nat) := s.iso.symm (eval d (mono e.power.symbol) (s.iso b) n)

theorem Methods.raised_eq (b : BitSeq) (n : Nat) :
    e.raised b n = BitSeq.fromInteger b.len (b.toInteger ^ n) := by
  erw [Methods.raised, e.power.law, raise, lift₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

theorem Methods.power_finite (b : BitSeq) (n : Nat) {w} (len : b.len = some w) (pos : 0 < w) :
    (e.raised b n).len = some w ∧ (e.raised b n).toInteger = (BitVec.ofInt w (b.toInteger ^ n)).toInt := by
  rw [e.raised_eq, len]; exact BitSeq.fromInteger_finite _ pos

theorem Methods.power_unbounded (b : BitSeq) (n : Nat) (len : b.len = none ∨ b.len = some 0) :
    (e.raised b n).toInteger = b.toInteger ^ n := by
  rw [e.raised_eq]; rcases len with h | h <;> simp only [h, BitSeq.fromInteger_zero, BitSeq.fromInteger_unbounded]

def Methods.run (o : Op) (u v : BitSeq) :=
  s.iso.symm (eval d (mono (e.binary o).symbol) (s.iso u) (s.iso v))

theorem Methods.run_eq (o : Op) : e.run o = BitSeq.binary (o.integer (profile t)) := by
  funext b c
  rw [Methods.run, (e.binary o).law]; simp only [lift₂, Equiv.symm_apply_apply]

theorem Methods.division (z : Bodies.Division) :
    e.run (.division z) = Bodies.Division.decode s (z.run s (profile t)) := by
  rw [e.run_eq, Bodies.Division.meaning]; rfl

theorem Methods.numeral_eq (n : Nat) :
    eval d (mono e.numeral.symbol) n = s.iso (BitSeq.fromInteger none n) := by
  rw [e.numeral.law]; exact Proofs.encode_eq d s none n

theorem Methods.step_eq (o : Step) (b : BitSeq) :
    eval d (mono (e.step o).symbol) (s.iso b) = s.iso (BitSeq.unary o.integer b) := by
  erw [(e.step o).law, lift₁, Equiv.symm_apply_apply]

theorem Methods.test_eq (o : Scalar.Comparison) (b c : BitSeq) :
    eval d (mono (e.test o).symbol) (s.iso b) (s.iso c) = o.eval b.toInteger c.toInteger := by
  rw [(e.test o).law]; simp only [compareV, Equiv.symm_apply_apply]; rfl

variable {hh ii} {h : Standard.Linked .hol hh} {i : Standard.Linked .isabelle ii}
variable {A : Representation.Shapes (D h)} {B : Representation.Shapes (D i)}
variable (a : Methods h A) (b : Methods i B) (V : HOL4.FromLem.Family.Vocabulary 0)

theorem power_cross (x : BitSeq) (n : Nat) :
    A.iso.symm (a.power.hol4 V (A.iso x) n) = B.iso.symm (b.power.isabelle (B.iso x) n) := by
  erw [Named.hol4_eq, Named.isabelle_eq]; simp only [raise, lift₁, Equiv.symm_apply_apply]

theorem binary_cross (o : Op) (x y : BitSeq) :
    A.iso.symm ((a.binary o).hol4 V (A.iso x) (A.iso y)) =
      B.iso.symm ((b.binary o).isabelle (B.iso x) (B.iso y)) := by
  erw [Named.hol4_eq, Named.isabelle_eq]
  simp only [lift₂, Equiv.symm_apply_apply]
  exact congrFun (congrFun (Proofs.binary_standard A V o) x) y

/-- Arbitrary HOL4 choices need not match the selected Isabelle operation at zero. -/
theorem choices_iff (z : Bodies.Division) (q r : Int → Int) :
    z.hol4 A (.hol q r) V = b.run (.division z) ↔
      (match z with | .quot => q = fun _ => 0 | .rem => r = id) := by
  rw [b.run_eq]; change _ = BitSeq.binary (z.op .isabelle) ↔ _
  rw [← z.isabelle_eq B .isabelle]; exact z.cross_target_iff A V B q r

theorem nonzero (z : Bodies.Division) (q r : Int → Int) (x y : BitSeq) (nz : y.toInteger ≠ 0) :
    z.hol4 A (.hol q r) V x y = b.run (.division z) x y := by
  rw [b.run_eq]; change _ = BitSeq.binary (z.op .isabelle) x y
  rw [← z.isabelle_eq B .isabelle]; exact z.cross_nonzero A V B q r x y nz

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
