module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.FromNumbers
open Shallow Elaboration Core
set_option maxRecDepth 60000

/-- Literal prover declarations with a narrowed Num import. -/
def client := lem_files% [
  "num.lem" => "type natural

type integer

val integerFromNatural : natural -> integer

declare hol      target_rep function integerFromNatural = `int_of_num`

declare isabelle target_rep function integerFromNatural = `int`",
  "machine_word.lem" => "open import Num

type mword 'a
declare isabelle target_sorts mword = `len`

class (Size 'a)
  val size : nat
end

declare isabelle target_rep type mword 'a = `Word.word` 'a
declare hol      target_rep type mword 'a = `words$word` 'a

type ty8

val proverWordFromInteger : forall 'a. integer -> mword 'a

declare isabelle target_rep function proverWordFromInteger = `Word.word_of_int`
declare hol      target_rep function proverWordFromInteger = `integer_word$i2w`

val wordFromInteger : forall 'a. Size 'a => integer -> mword 'a

let inline {isabelle;hol;coq} wordFromInteger i = proverWordFromInteger i

val wordFromNatural : forall 'a. Size 'a => natural -> mword 'a

declare hol      target_rep function wordFromNatural = `words$n2w`

let inline {isabelle} wordFromNatural n =
  wordFromInteger (integerFromNatural n)"]

def sources : Sources := (fun {ss} (_ : Parsed ss) => ss) client
def integer : Scheme :=
  (Classes.Qualified.mk ⟨1, Scalar.integer.arr (mword (.param 0))⟩ [⟨sizeClass, 0⟩]).lower
def natural : Scheme := SizeOp.fromNatural.qualified.lower

def fromInt := ["Machine_word", "wordFromInteger"]
def fromNat := SizeOp.fromNatural.key

/-- Neither operation depends on the payload of the dictionary. -/
noncomputable def ofInt (δ : TyEnv 1) (_ : Nat × Bool) := BitVec.ofInt (dimindex.width (δ 0))
noncomputable def ofNat (δ : TyEnv 1) (_ : Nat × Bool) (n : Nat) := BitVec.ofNat (dimindex.width (δ 0)) n

/-- Public lookup and two native observations of the same value. -/
def Interprets {t} (d : Standard.Linked t sources) (k : Key) (s : Scheme)
    {A : TyEnv s.arity → Type} (v : ∀ δ, A δ) : Prop :=
  letI := d.prepared.types
  let a := d.development
  let M := a.world.runtimeAt a.files.extension.types_eq
  ∃ x : Shallow.Value a k s, Shallow.value? a k s = some x ∧ x.key = k ∧ ∀ δ,
    let r : Ref a.world.frag s.arity := ⟨s, x.symbol, Ty.param⟩
    HEq (x.apply δ) (v δ) ∧
      (∀ V, HEq (HOL4.FromLem.Family.read V (.global r) (String.intercalate "." k) M δ) (v δ)) ∧
      HEq ((ToIsabelle.nativeEquiv d.prepared.types δ _).symm
        (ToIsabelle.value (ToIsabelle.encodeTable M) (.global r) δ)) (v δ)

/-- Both overloaded conversions and the shared primitive operations. -/
abbrev fragment (d : CrossTarget.Linked sources) :=
  CrossTarget.dependencies (CrossTarget.world d.hol) (CrossTarget.world d.isa)
    (fun k => k = fromInt ∨ k = fromNat ∨ Agreement.keys d k)

end Silmaril.Logic.Lem.Library.Word.FromNumbers
