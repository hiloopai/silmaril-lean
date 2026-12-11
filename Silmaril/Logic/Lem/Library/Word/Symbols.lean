module

public import Silmaril.Logic.Lem.Library.Word.Size
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # Typed primitive schemes of Word and Machine_word -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

open Core Elaboration

inductive BitOp where
  | neg | logic (op : LogicOp) | shift (op : Shift)
  deriving DecidableEq, Repr

def bitOps : List BitOp :=
  [.neg, .logic .land, .logic .lor, .logic .lxor, .shift .left, .shift .right, .shift .arithmetic]

def BitOp.ty {n} (a : Ty n) : BitOp → Ty n
  | .neg => .arr a a
  | .logic _ => .arr a (.arr a a)
  | .shift _ => .arr a (.arr .nat a)

def BitOp.names : BitOp → String × String
  | .neg => ("Lnot", "lNot")
  | .logic .land => ("Land", "lAnd")
  | .logic .lor => ("Lor", "lOr")
  | .logic .lxor => ("Lxor", "lXor")
  | .shift .left => ("Lsl", "shiftLeft")
  | .shift .right => ("Lsr", "shiftRight")
  | .shift .arithmetic => ("Asr", "arithShiftRight")

/-- Prover externals. No source-defined wrapper, instance or
dictionary is supplied by this catalogue. -/
inductive Symbol where
  | sized (op : SizeOp)
  | compat32 (op : BitOp)
  | int32 (op : BitOp) | int64 (op : BitOp) | bits (op : BitOp)
  | arithmetic (op : Arithmetic) | compare (op : Compare)
  | nativeSize | theValue | length | signed | unsigned | fromInt | natural | toHex | bitlist
  | concat | extract | update | setBit | getBit | msb | lsb | rotateRight | rotateLeft | uminus
  deriving DecidableEq, Repr

/-- Unconstrained operations. Size-qualified installation also requires class notes. -/
def symbols : List Symbol :=
  bitOps.flatMap (fun op => [.int32 op, .int64 op, .bits op]) ++
    [.arithmetic .plus, .arithmetic .minus, .arithmetic .times, .arithmetic .unsignedDivide,
     .arithmetic .signedDivide, .arithmetic .modulo, .compare .signedLess, .compare .signedLessEq,
     .compare .unsignedLess, .compare .unsignedLessEq, .nativeSize, .theValue, .length,
     .signed, .unsigned, .fromInt, .natural, .toHex, .bitlist, .concat, .extract, .update,
     .setBit, .getBit, .msb, .lsb, .rotateRight, .rotateLeft, .uminus]

namespace Symbol

def owner : Symbol → Key
  | .compat32 _ => ["BitwiseCompatibility"]
  | .int32 _ | .int64 _ => ["Word"]
  | _ => ["Machine_word"]

def name : Symbol → String
  | .sized o => o.name
  | .compat32 .neg => "lnot"
  | .compat32 (.logic .land) => "land"
  | .compat32 (.logic .lor) => "lor"
  | .compat32 (.logic .lxor) => "lxor"
  | .compat32 (.shift .left) => "lsl"
  | .compat32 (.shift .right) => "lsr"
  | .compat32 (.shift .arithmetic) => "asr"
  | .int32 o => "int32" ++ o.names.1
  | .int64 o => "int64" ++ o.names.1
  | .bits o => o.names.2
  | .arithmetic .plus => "plus" | .arithmetic .minus => "minus" | .arithmetic .times => "times"
  | .arithmetic .unsignedDivide => "unsignedDivide" | .arithmetic .signedDivide => "signedDivide"
  | .arithmetic .modulo => "modulo"
  | .compare .signedLess => "signedLess" | .compare .signedLessEq => "signedLessEq"
  | .compare .unsignedLess => "unsignedLess" | .compare .unsignedLessEq => "unsignedLessEq"
  | .nativeSize => "native_size" | .theValue => "the_value" | .length => "word_length"
  | .signed => "signedIntegerFromWord" | .unsigned => "unsignedIntegerFromWord"
  | .fromInt => "proverWordFromInteger" | .natural => "naturalFromWord"
  | .toHex => "wordToHex" | .bitlist => "bitlistFromWord"
  | .concat => "word_concat" | .extract => "word_extract" | .update => "word_update"
  | .setBit => "setBit" | .getBit => "getBit" | .msb => "msb" | .lsb => "lsb"
  | .rotateRight => "rotateRight" | .rotateLeft => "rotateLeft" | .uminus => "uminus"

def key (s : Symbol) := s.owner ++ [s.name]

/-- Isabelle selects a Lem definition of wordToHex. Leave it to the ordinary linker. -/
def enabled (t : Surface.Target) (s : Symbol) : Bool :=
  match s with
  | .compat32 _ => t == .isabelle
  | .sized o => o.enabled t
  | _ => t == .hol || (t == .isabelle && s != .toHex)

abbrev w {n} (i : Fin n) := mword (.param i)
local infixr:60 " ⟶ " => Ty.arr

def scheme : Symbol → Scheme
  | .sized o => o.qualified.lower
  | .compat32 (.shift _) =>
    let a := Numbers.FixedTypes.int32
    ⟨0, a ⟶ a ⟶ a⟩
  | .compat32 o | .int32 o => ⟨0, o.ty Numbers.FixedTypes.int32⟩
  | .int64 o => ⟨0, o.ty Numbers.FixedTypes.int64⟩
  | .bits o => ⟨1, o.ty (w 0)⟩
  | .arithmetic _ => ⟨1, w 0 ⟶ w 0 ⟶ w 0⟩
  | .compare _ => ⟨1, w 0 ⟶ w 0 ⟶ .bool⟩
  | .nativeSize => ⟨1, .nat⟩
  | .theValue => ⟨1, itself (.param 0)⟩
  | .length => ⟨1, w 0 ⟶ .nat⟩
  | .signed | .unsigned => ⟨1, w 0 ⟶ Scalar.integer⟩
  | .fromInt => ⟨1, Scalar.integer ⟶ w 0⟩
  | .natural => ⟨1, w 0 ⟶ Scalar.natural⟩
  | .toHex => ⟨1, w 0 ⟶ Scalar.string⟩
  | .bitlist => ⟨1, w 0 ⟶ .list .bool⟩
  | .concat => ⟨3, w 0 ⟶ w 1 ⟶ w 2⟩
  | .extract => ⟨2, .nat ⟶ .nat ⟶ w 0 ⟶ w 1⟩
  | .update => ⟨2, w 0 ⟶ .nat ⟶ .nat ⟶ w 1 ⟶ w 0⟩
  | .setBit => ⟨1, w 0 ⟶ .nat ⟶ .bool ⟶ w 0⟩
  | .getBit => ⟨1, w 0 ⟶ .nat ⟶ .bool⟩
  | .msb | .lsb => ⟨1, w 0 ⟶ .bool⟩
  | .rotateRight | .rotateLeft => ⟨1, .nat ⟶ w 0 ⟶ w 0⟩
  | .uminus => ⟨1, w 0 ⟶ w 0⟩

/-- HOL4 n2l 16 emits the least significant digit first, including one digit at zero. -/
def hexDigits (n : Nat) : List Nat :=
  if n < 16 then [n] else n % 16 :: hexDigits (n / 16)
termination_by n

def hex (n : Nat) : List UInt8 :=
  ((hexDigits n).map fun i => (if i < 10 then 48+i else 65+(i-10)).toUInt8).reverse

def meaning (b : Backend) (P : Profile) (D : TypeModel) :
    (s : Symbol) → (δ : TyEnv s.scheme.arity) → @Val _ (P.types D) δ s.scheme.body
  | .sized o, δ => o.meaning P D δ
  | .compat32 (.shift o), _ => fun x y => o.run x (BitVec.toNat y)
  | .compat32 .neg, _ | .int32 .neg, _ | .int64 .neg, _ | .bits .neg, _ => BitVec.not
  | .compat32 (.logic o), _ | .int32 (.logic o), _ | .int64 (.logic o), _ | .bits (.logic o), _ => o.run
  | .int32 (.shift o), _ | .int64 (.shift o), _ | .bits (.shift o), _ => o.run
  | .arithmetic o, _ => o.run
  | .compare o, _ => o.run
  | .nativeSize, δ => P.width (δ (0 : Fin 1))
  | .theValue, _ => ()
  | .length, δ => fun _ => P.width (δ (0 : Fin 1))
  | .signed, _ => BitVec.toInt
  | .unsigned, _ => fun x => Int.ofNat (BitVec.toNat x)
  | .fromInt, δ => BitVec.ofInt (P.width (δ (0 : Fin 1)))
  | .natural, _ => BitVec.toNat
  | .toHex, _ => fun x => hex (BitVec.toNat x)
  | .bitlist, _ => toBl
  | .concat, δ => Word.concat (P.width (δ (2 : Fin 3)))
  | .extract, δ => b.extract (P.width (δ (1 : Fin 2)))
  | .update, _ => b.update
  | .setBit, _ => Word.setBit
  | .getBit, _ => BitVec.getLsbD
  | .msb, _ => BitVec.msb
  | .lsb, _ => fun x => BitVec.getLsbD x 0
  | .rotateRight, _ => fun i x => BitVec.rotateRight x i
  | .rotateLeft, _ => fun i x => BitVec.rotateLeft x i
  | .uminus, _ => BitVec.neg

end Symbol

inductive Primitive : Scheme → Type where
  | symbol (e : Symbol) : Primitive e.scheme

def fragment : Fragment := ⟨Primitive⟩

def model (b : Backend) (P : Profile) (D : TypeModel) : @Model (P.types D) fragment
  | _, .symbol s => s.meaning b P D

def Symbol.ref (s : Symbol) : Ref fragment s.scheme.arity :=
  ⟨s.scheme, .symbol s, Ty.param⟩

def Symbol.body (s : Symbol) : Body fragment s.scheme :=
  s.ref.term s.scheme.body.subst_id

theorem Symbol.eval (s : Symbol) (b : Backend) (P : Profile) (D : TypeModel)
    (δ : TyEnv s.scheme.arity) :
    letI := P.types D
    s.body.value (model b P D) δ = s.meaning b P D δ := by
  let _ := P.types D
  exact eq_of_heq (s.ref.eval_term s.scheme.body.subst_id (model b P D) δ _)

end Silmaril.Logic.Lem.Library.Word
