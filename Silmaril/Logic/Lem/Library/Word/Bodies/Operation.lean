module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Write
public import Silmaril.Logic.Lem.Library.Word.Bodies.View
public import Silmaril.Logic.Lem.Library.Word.SequenceOps

/-! # Closed sequence operations and their independent meanings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration

inductive Operation where
  | fromList | clean | invert | shift | resize
  | readList | writeList | read | write
  deriving DecidableEq

namespace Operation
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def name : Operation → String
  | .fromList => "bitSeqFromBoolList"
  | .clean => "cleanBitSeq"
  | .invert => "bitSeqNot"
  | .shift => "bitSeqArithmeticShiftRight"
  | .resize => "resizeBitSeq"
  | .readList => "integerFromBoolList"
  | .writeList => "boolListFromInteger"
  | .read => "integerFromBitSeq"
  | .write => "bitSeqFromInteger"

def ty : Operation → Ty 0
  | .fromList => bits.arr (opt seq)
  | .clean | .invert => seq.arr seq
  | .shift => seq.arr (.arr .nat seq)
  | .resize => (opt .nat).arr (seq.arr seq)
  | .readList => signedBits.arr int
  | .writeList => int.arr signedBits
  | .read => seq.arr int
  | .write => (opt .nat).arr (int.arr seq)

def inputs : Operation → List Surface.File
  | .fromList => Text.bitSeqFromBoolList.val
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
  | .shift | .resize => Compiled.withCleanBitSeq s t
  | .readList => withAccumulator s t
  | .writeList => writeSite s t
  | .read => withReadBits s t
  | .write => withWriteBits s t
  | _ => Dependencies.withDest_init s t

def term (d : Operation) : Body (d.parent s t).world.frag ⟨0,d.ty⟩ :=
  match d with
  | .fromList => Compiled.bitSeqFromBoolListBody s t
  | .clean => Compiled.cleanBitSeqBody s t
  | .invert => Compiled.bitSeqNotBody s t
  | .shift => Compiled.bitSeqArithmeticShiftRightBody s t
  | .resize => Compiled.resizeBitSeqBody s t
  | .readList => readBitsBody s t
  | .writeList => writeBitsBody s t
  | .read => readSeqBody s t
  | .write => writeSeqBody s t

def reference (d : Operation) : Den base d.ty :=
  match d with
  | .fromList => fun xs => option s seq ((BitSeq.fromBoolList xs).map (iso s))
  | .clean => fun x => iso s ((iso s).symm x).clean
  | .invert => fun x => iso s ((iso s).symm x).complement
  | .shift => fun x n => iso s (((iso s).symm x).shiftArithmetic n)
  | .resize => fun n x => iso s (BitSeq.resize ((option s .nat).symm n) ((iso s).symm x))
  | .readList => fun x => BitSeq.integer x.1 x.2
  | .writeList => fun i => ((BitSeq.infinite i).sign, (BitSeq.infinite i).low)
  | .read => fun x => ((iso s).symm x).toInteger
  | .write => fun n i => iso s (BitSeq.fromInteger ((option s .nat).symm n) i)

end Operation
end Silmaril.Logic.Lem.Library.Word.Bodies
