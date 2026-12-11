module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Padding
public import Silmaril.Logic.Lem.Library.Word.Bodies.Combine
public import Silmaril.Logic.Lem.Library.Word.Bodies.View
public import Silmaril.Logic.Lem.Library.Word.SequenceOps

/-! # Closed sequence operations and their independent meanings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration

/-- Carry both arguments and the result across an arbitrary allocation. -/
def binaryView {base} (s : Representation.Shapes (Scalar.types base)) :
    (BitSeq → BitSeq → BitSeq) ≃ Den base (seq.arr (seq.arr seq)) :=
  (iso s).arrowCongr ((iso s).arrowCongr (iso s))

inductive Operation where
  | fromList | clean | invert | shift | resize
  | readList | writeList | read | write
  | listBits | left | right | unaryOp | binaryOp | combine
  deriving DecidableEq

namespace Operation
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def name : Operation → String
  | .unaryOp => "bitSeqArithUnaryOp"
  | .binaryOp => "bitSeqArithBinOp"
  | .combine => "bitSeqBinop"
  | .fromList => "bitSeqFromBoolList"
  | .listBits => "boolListFrombitSeq"
  | .left => "bitSeqShiftLeft"
  | .right => "bitSeqLogicalShiftRight"
  | .clean => "cleanBitSeq"
  | .invert => "bitSeqNot"
  | .shift => "bitSeqArithmeticShiftRight"
  | .resize => "resizeBitSeq"
  | .readList => "integerFromBoolList"
  | .writeList => "boolListFromInteger"
  | .read => "integerFromBitSeq"
  | .write => "bitSeqFromInteger"

def ty : Operation → Ty 0
  | .unaryOp => unaryTy
  | .binaryOp => binaryTy
  | .combine => combineTy
  | .fromList => bits.arr (opt seq)
  | .clean | .invert => seq.arr seq
  | .listBits => .arr .nat (seq.arr bits)
  | .left | .right | .shift => seq.arr (.arr .nat seq)
  | .resize => (opt .nat).arr (seq.arr seq)
  | .readList => signedBits.arr int
  | .writeList => int.arr signedBits
  | .read => seq.arr int
  | .write => (opt .nat).arr (int.arr seq)

def inputs : Operation → List Surface.File
  | .unaryOp => Text.bitSeqArithUnaryOp.val
  | .binaryOp => Text.bitSeqArithBinOp.val
  | .combine => Text.bitSeqBinop.val
  | .fromList => Text.bitSeqFromBoolList.val
  | .listBits => Text.padSignature.val ++ Text.boolListFrombitSeq.val
  | .left => Text.bitSeqShiftLeft.val
  | .right => Text.bitSeqLogicalShiftRight.val
  | .clean => Text.cleanBitSeq.val
  | .invert => Text.bitSeqNot.val
  | .shift => Text.bitSeqArithmeticShiftRight.val
  | .resize => Text.resizeBitSeq.val
  | .readList => Text.integerSignature.val ++ Text.integerFromBoolList.val
  | .writeList => Text.writeSignature.val ++ Text.boolListFromInteger.val
  | .read => Text.integerFromBitSeq.val
  | .write => Text.bitSeqFromInteger.val

/-- Read the actual val, including the named type applications. -/
def declared (d : Operation) : Option Signature := do
  let f ← d.inputs.head?
  let .spec x none sch := (← f.decls.head?).val | none
  guard (x.val == d.name)
  return (← (signatureIn (visible false) 64 sch).toOption).val

private def matchesType (a : Ty 0) : Option Signature → Bool
  | some ⟨[], b⟩ => decide (b = a)
  | _ => false

private theorem matched {a sig} (h : matchesType a sig) : sig = some (plain a) := by
  cases sig with
  | none => cases h
  | some x => cases x with | mk ps b => cases ps <;> simp_all [matchesType]

open scoped Shallow in
theorem declared_eq (d : Operation) : d.declared = some (plain d.ty) := by
  apply matched; cases d <;> lem_rfl

def parent : Operation → Site s t
  | .unaryOp => arithmeticSite s t
  | .binaryOp => withMax s t
  | .combine => combineSite s t
  | .listBits => withPad s t
  | .left | .right => padSite s t
  | .shift | .resize => Compiled.withCleanBitSeq s t
  | .readList => withAccumulator s t
  | .writeList => writeSite s t
  | .read => withReadBits s t
  | .write => withWriteBits s t
  | _ => Dependencies.withDest_init s t

def term (d : Operation) : Body (d.parent s t).world.frag ⟨0,d.ty⟩ :=
  match d with
  | .unaryOp => unaryBody s t
  | .binaryOp => binaryBody s t
  | .combine => combineBody s t
  | .listBits => toListBody s t
  | .left => shlBody s t
  | .right => shrBody s t
  | .fromList => Compiled.bitSeqFromBoolListBody s t
  | .clean => Compiled.cleanBitSeqBody s t
  | .invert => Compiled.bitSeqNotBody s t
  | .shift => Compiled.bitSeqArithmeticShiftRightBody s t
  | .resize => Compiled.resizeBitSeqBody s t
  | .readList => readBitsBody s t
  | .writeList => writeBitsBody s t
  | .read => readSeqBody s t
  | .write => writeSeqBody s t

abbrev Native : Operation → Type
  | .unaryOp => (Int → Int) → BitSeq → BitSeq
  | .binaryOp => (Int → Int → Int) → BitSeq → BitSeq → BitSeq
  | .combine => (Bool → Bool → Bool) → BitSeq → BitSeq → BitSeq
  | .fromList => List Bool → Option BitSeq
  | .clean | .invert => BitSeq → BitSeq
  | .listBits => Nat → BitSeq → List Bool
  | .left | .right | .shift => BitSeq → Nat → BitSeq
  | .resize => Option Nat → BitSeq → BitSeq
  | .readList => Bool × List Bool → Int
  | .writeList => Int → Bool × List Bool
  | .read => BitSeq → Int
  | .write => Option Nat → Int → BitSeq

/-- Read and write functions on any allocation via the constructor bijections. -/
def view (d : Operation) : d.Native ≃ Den base d.ty :=
  match d with
  | .unaryOp => (Equiv.refl _).arrowCongr ((iso s).arrowCongr (iso s))
  | .binaryOp => (Equiv.refl _).arrowCongr (binaryView s)
  | .combine => (Equiv.refl _).arrowCongr (binaryView s)
  | .fromList => (Equiv.refl (List Bool)).arrowCongr (((iso s).optionCongr).trans (option s seq))
  | .clean | .invert => (iso s).arrowCongr (iso s)
  | .listBits => (Equiv.refl Nat).arrowCongr ((iso s).arrowCongr (Equiv.refl (List Bool)))
  | .left | .right | .shift => (iso s).arrowCongr ((Equiv.refl Nat).arrowCongr (iso s))
  | .resize => (option s .nat).arrowCongr ((iso s).arrowCongr (iso s))
  | .readList | .writeList => Equiv.refl _
  | .read => (iso s).arrowCongr (Equiv.refl Int)
  | .write => (option s .nat).arrowCongr ((Equiv.refl Int).arrowCongr (iso s))

def algorithm (d : Operation) : d.Native :=
  match d with
  | .unaryOp => BitSeq.unary
  | .binaryOp => BitSeq.binary
  | .combine => BitSeq.combine
  | .fromList => BitSeq.fromBoolList
  | .clean => BitSeq.clean
  | .invert => BitSeq.complement
  | .listBits => BitSeq.boolList
  | .left => BitSeq.shiftLeft
  | .right => BitSeq.shiftLogical
  | .shift => BitSeq.shiftArithmetic
  | .resize => BitSeq.resize
  | .readList => fun x => BitSeq.integer x.1 x.2
  | .writeList => fun i => ((BitSeq.infinite i).sign, (BitSeq.infinite i).low)
  | .read => BitSeq.toInteger
  | .write => BitSeq.fromInteger

def reference (d : Operation) : Den base d.ty :=
  match d with
  | .unaryOp => fun f x => iso s (BitSeq.unary f ((iso s).symm x))
  | .binaryOp => fun f x y => iso s (BitSeq.binary f ((iso s).symm x) ((iso s).symm y))
  | .combine => fun f x y => iso s (BitSeq.combine f ((iso s).symm x) ((iso s).symm y))
  | .fromList => fun xs => option s seq ((BitSeq.fromBoolList xs).map (iso s))
  | .clean => fun x => iso s ((iso s).symm x).clean
  | .invert => fun x => iso s ((iso s).symm x).complement
  | .listBits => fun n x => BitSeq.boolList n ((iso s).symm x)
  | .left => fun x n => iso s (((iso s).symm x).shiftLeft n)
  | .right => fun x n => iso s (((iso s).symm x).shiftLogical n)
  | .shift => fun x n => iso s (((iso s).symm x).shiftArithmetic n)
  | .resize => fun n x => iso s (BitSeq.resize ((option s .nat).symm n) ((iso s).symm x))
  | .readList => fun x => BitSeq.integer x.1 x.2
  | .writeList => fun i => ((BitSeq.infinite i).sign, (BitSeq.infinite i).low)
  | .read => fun x => ((iso s).symm x).toInteger
  | .write => fun n i => iso s (BitSeq.fromInteger ((option s .nat).symm n) i)

theorem view_algorithm (d : Operation) : d.view s d.algorithm = d.reference s := by cases d <;> rfl

end Operation
end Silmaril.Logic.Lem.Library.Word.Bodies
