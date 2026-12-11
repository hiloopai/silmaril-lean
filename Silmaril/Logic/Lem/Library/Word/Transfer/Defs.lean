module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.Lem.Library.Word.Bodies.Combine
public import Silmaril.Logic.Lem.Library.Word.Bodies.Division
public import Silmaril.Logic.Lem.Library.Word.Symbols

/-! # Moving between allocated Word sequences and machine words

Both directions evaluate the checked Word bindings. Projection reads
the signed value, including when the original length differs. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Transfer
open Core Bodies

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def project (n : Nat) (v : Den base seq) : BitVec n :=
  BitVec.ofInt n (readSeq s t v)

def represent {n : Nat} (x : BitVec n) : Den base seq :=
  writeSeq s t (option s .nat (some n)) x.toInt

def recast {m : Nat} (n : Nat) (x : BitVec m) : BitVec n :=
  project s t n (Compiled.resizeBitSeq s t (option s .nat (some n)) (represent s t x))

/-- Machine operations compared by converting to and from signed sequences. -/
inductive Conversion where
  | readSigned | readUnsigned | inject | bits | castSigned | castUnsigned | signedDivision
  | bitwise (op : BitOp)

def Conversion.symbol : Conversion → Symbol
  | .readSigned => .signed
  | .readUnsigned => .unsigned
  | .inject => .fromInt
  | .bits => .bitlist
  | .castSigned => .sized .signExtend
  | .castUnsigned => .sized .zeroExtend
  | .signedDivision => .arithmetic .signedDivide
  | .bitwise op => .bits op

/-- Pointwise comparison on an implementation of the actual native
scheme. The cast dictionaries and the two widths are independent. -/
def Conversion.Compares (P : Profile) (D : TypeModel) :
    (a : Conversion) → (δ : TyEnv a.symbol.scheme.arity) →
    @Val _ (P.types D) δ a.symbol.scheme.body → Prop
  | .readSigned, _, f => ∀ x, readSeq s t (represent s t x) = f x
  | .readUnsigned, _, f => ∀ x, readSeq s t (represent s t x) = f x ↔ x.msb = false
  | .inject, δ, f => ∀ i, let n := P.width (δ (0 : Fin 1))
      project s t n (writeSeq s t (option s .nat (some n)) i) = f i
  | .bits, δ, f => ∀ x, (toList s t (P.width (δ (0 : Fin 1))) (represent s t x)).reverse = f x
  | .castSigned, δ, f => ∀ dict x, recast s t (P.width (δ (1 : Fin 2))) x = f dict x
  | .castUnsigned, δ, f => ∀ dict x,
      recast s t (P.width (δ (1 : Fin 2))) x = f dict x ↔
        P.width (δ (1 : Fin 2)) ≤ P.width (δ (0 : Fin 2)) ∨ x.msb = false
  | .bitwise .neg, δ, f => ∀ x,
      let n := P.width (δ (0 : Fin 1))
      project s t n (Compiled.bitSeqNot s t x) = f (project s t n x)
  | .bitwise (.shift k), δ, f => ∀ (x : BitSeq) (i : Nat),
      let n := P.width (δ (0 : Fin 1))
      let v := f (project s t n (iso s x)) i
      x.len = some n →
        match k with
        | .arithmetic => project s t n (Compiled.bitSeqArithmeticShiftRight s t (iso s x) i) = v
        | .left => project s t n (shl s t (iso s x) i) = v ↔ v.msb = x.sign
        | .right => project s t n (shr s t (iso s x) i) = v ↔ x.sign = false ∨ i ≤ 1 ∨ n ≤ 1
  | .bitwise (.logic op), δ, f => ∀ x y,
      let n := P.width (δ (0 : Fin 1))
      project s t n (Bitwise.run s t op x y) = f (project s t n x) (project s t n y)
  | .signedDivision, δ, f => ∀ (p : Numbers.Profile) (x y : BitVec (P.width (δ (0 : Fin 1)))),
      let n := P.width (δ (0 : Fin 1))
      project s p.target n (Division.quot.run s p (represent s p.target x) (represent s p.target y)) = f x y ↔
        if y.toInt = 0 then (↑(2^n : Nat) : Int) ∣ p.quotient x.toInt 0
        else y.toInt ∣ x.toInt ∨ (0 ≤ x.toInt ↔ 0 ≤ y.toInt)

end Silmaril.Logic.Lem.Library.Word.Transfer
