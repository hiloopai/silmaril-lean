module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
public import Silmaril.Logic.Lem.Library.Strings.Signed.Defs

/-! # Ground types and operations of the two String assertion exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted

open Core Standard.VerifiedTargets.Emitted
open Numbers.Emitted (Closed)
open Numbers.Emitted.Arithmetic (bytes Entry)

inductive Kind where
  | byte | chars | string | count
  deriving DecidableEq, Repr

def Kind.source : Kind → Ty 0
  | .byte => Scalar.char
  | .chars => bytes
  | .string => Scalar.string
  | .count => .nat

/-- Only the native reader identifies strings with character lists. -/
def Kind.target : Kind → Ty 0
  | .byte => Scalar.char
  | .chars | .string => bytes
  | .count => .nat

abbrev D := Numbers.Emitted.Native.D
def Kind.carrier (k : Kind) := @Val 0 D Fin.elim0 k.target

instance (k : Kind) : DecidableEq k.carrier :=
  match k with
  | .byte => inferInstanceAs (DecidableEq UInt8)
  | .chars | .string => inferInstanceAs (DecidableEq (List UInt8))
  | .count => inferInstanceAs (DecidableEq Nat)

def Kind.view (k : Kind) (base : TypeModel) :
    @Val 0 (Scalar.types base) Fin.elim0 k.source ≃ k.carrier := by
  cases k <;> exact Equiv.refl _

abbrev branch (a : Ty 0) := Scalar.char.arr (bytes.arr a)
abbrev casesH (a : Ty 0) := bytes.arr (a.arr ((branch a).arr a))
abbrev casesI (a : Ty 0) := a.arr ((branch a).arr (bytes.arr a))

def listCase {α : Type} (xs : List UInt8) (z : α) (c : UInt8 → List UInt8 → α) :=
  match xs with | [] => z | b :: bs => c b bs

inductive Head where
  | byteEq | listEq | countEq | neg | nil | caseH | caseI
  deriving DecidableEq

def Kind.head : Kind → Head
  | .byte => .byteEq | .chars | .string => .listEq | .count => .countEq

abbrev Head.ty : Head → Ty 0
  | .byteEq => Basic.cmpTy Scalar.char
  | .listEq => Basic.cmpTy bytes
  | .countEq => Basic.cmpTy .nat
  | .neg => .arr .bool .bool
  | .nil => bytes
  | .caseH => casesH .bool
  | .caseI => casesI .bool

def Head.key (isa : Bool) : Head → Elaboration.Key
  | .byteEq | .listEq | .countEq => if isa then ["HOL","eq"] else ["min","="]
  | .neg => if isa then ["HOL","Not"] else ["bool","~"]
  | .nil => if isa then ["List","list.Nil"] else ["list","NIL"]
  | .caseH => ["list","list_CASE"]
  | .caseI => ["List","list.case_list"]

def Head.run (h : Head) : @Val _ D Fin.elim0 h.ty :=
  match h with
  | .byteEq => fun (x y : UInt8) => decide (x = y)
  | .listEq => fun (x y : List UInt8) => decide (x = y)
  | .countEq => fun (x y : Nat) => decide (x = y)
  | .neg => Bool.not
  | .nil => []
  | .caseH => listCase
  | .caseI => fun z c xs => listCase xs z c

/-- Reuse the numeric reader's digit constructors, injections, negation
and byte decoding. Accept only the qualified instances used here. -/
def operations (isa : Bool) : List Entry :=
  let theory := if isa then "Lem_string_extra" else "lem_string_extra"
  let digits := (Numbers.Emitted.Native.ops isa).filter (· ∈
    [.zero,.bit1,.bit2,.numeral,.inject,.neg,.one,.low,.high,.integer,.intOne])
  let literals := (Numbers.Emitted.Arithmetic.strings isa).filter fun o =>
    o.name ∈ ["list.Cons","CONS","char.Char","CHR"]
  digits.map (Numbers.Emitted.Arithmetic.copied isa) ++ literals ++
    [⟨theory,"stringFromInt",Scalar.integer.arr bytes,signedDecimal⟩,
     ⟨theory,"stringFromInteger",Scalar.integer.arr bytes,signedDecimal⟩] ++
  if isa then
    [⟨"Groups","zero_class.zero",.nat,(0 : Nat)⟩, ⟨"Groups","one_class.one",.nat,(1 : Nat)⟩,
     ⟨"Groups","zero_class.zero",Scalar.integer,(0 : Int)⟩,
     ⟨"Num","numeral_class.numeral",Scalar.numeral.arr .nat,Numbers.Emitted.Arithmetic.fromDigit⟩,
     ⟨"List","replicate",.arr .nat (Scalar.char.arr bytes),List.replicate⟩,
     ⟨"List","append",bytes.arr (bytes.arr bytes),List.append⟩,
     ⟨"Nat","size_class.size",bytes.arr .nat,List.length⟩,
     ⟨"List","list.case_list",casesI bytes,fun z c xs => listCase xs z c⟩,
     ⟨theory,"stringFromNat",.arr .nat bytes,decimal⟩,
     ⟨theory,"stringFromNatural",.arr .nat bytes,decimal⟩]
  else
    [⟨"num","0",.nat,(0 : Nat)⟩,
     ⟨"string","EXPLODE",bytes.arr bytes,id⟩, ⟨"string","IMPLODE",bytes.arr bytes,id⟩,
     ⟨"rich_list","REPLICATE",.arr .nat (Scalar.char.arr bytes),List.replicate⟩,
     ⟨"list","APPEND",bytes.arr (bytes.arr bytes),List.append⟩,
     ⟨"list","LENGTH",bytes.arr .nat,List.length⟩,
     ⟨"list","list_CASE",casesH bytes,listCase⟩,
     ⟨"ASCIInumbers","num_to_dec_string",.arr .nat bytes,numToDecString⟩]

def F := (Ground.fragment Head.ty).sum (Ground.fragment (@Numbers.Op.ty D))

def headRef (h : Head) : Ref F 0 := (Ground.ref Head.ty h).map Hom.left

def head (h : Head) : Closed F h.ty :=
  (headRef h).term (by cases h <;> rfl)

def equal (k : Kind) : Closed F (Basic.cmpTy k.target) :=
  (headRef k.head).term (by cases k <;> rfl)

def model : @Model D F
  | _, .inl (.op h), δ => Numbers.atEnv h.run δ
  | _, .inr (.op e), δ => e.run δ

def table (isa : Bool) : ImportsTable F where
  name r := match r.sym with
    | .inl x => (Ground.op x).key isa
    | .inr x => (Ground.op x).key
  instances := [Head.byteEq,.listEq,.countEq,.neg,.nil,if isa then .caseI else .caseH].map headRef ++
    (operations isa).map fun e => ((Ground.ref (@Numbers.Op.ty D) e).map Hom.right : Ref F 0)

abbrev eval {a} (v : Closed F a) := @Term.value _ D _ _ model v Fin.elim0

/-- Outside the byte range HOL4 does not constrain CHR by the inverse of ORD.
In this ground profile every occurrence is fully applied outside a binder. -/
def byteRange : {d : Nat} → Linked F 0 d → Bool
  | 0, .app (.global r) x =>
    if (table false).name r == ["string","CHR"] then
      match x.check Fin.elim0 .nat with
      | some n => decide ((show Nat from eval n) < 256) && byteRange x
      | none => false
    else byteRange x
  | _, .global r => (table false).name r != ["string","CHR"]
  | _, .lam _ x => byteRange x
  | _, .app f x => byteRange f && byteRange x
  | _, .bool _ | _, .var _ => true

def same? {a} (x y : Closed F a) : Option (PLift (x = y)) :=
  (Directives.Linker.sameSyntaxWith (Ground.symbolEq.sum (fun _ _ _ => none)) x.erase y.erase).map
    fun h => ⟨Term.erase_injective h.down⟩

def emptyCase (isa : Bool) : Closed F .bool :=
  let other : Closed F (branch .bool) := .lam (.lam (.bool false))
  if isa then .app (.app (.app (head .caseI) (.bool true)) other) (head .nil)
  else .app (.app (.app (head .caseH) (head .nil)) (.bool true)) other

end Silmaril.Logic.Lem.Library.Strings.Emitted
