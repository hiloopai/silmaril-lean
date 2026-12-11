module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Thms

/-! # Ground operations as they occur in the native Machine_word assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
open Assertions (isa)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
abbrev Op := Numbers.Op (D d)
abbrev machine (t : Surface.Target) := if isa t then "Lem_machine_word" else "lem_machine_word"

def fieldTy : Ty 0 → Fields
  | .arr a b => "arr" :: fieldTy a ++ fieldTy b
  | .named ⟨["Machine_word"], name, 1, 0⟩ _ args =>
    match args 0 with
    | .named ⟨["Machine_word"], ty, 0, 0⟩ .. =>
      [(if name == "mword" then "word" else name) ++ toString (widthCandidate ty)]
    | _ => ["unsupported"]
  | a => Standard.VerifiedTargets.Emitted.typeFields a

abbrev ind (n : Nat) := indexTy (n := 0) ("ty" ++ toString n)
abbrev ty (n : Nat) := mword (ind n)

structure Width where
  n : Nat
  found : (P d).lookup ("ty" ++ toString n) = some n

def width? (n : Nat) : Option (Width d) :=
  if h : (P d).lookup ("ty" ++ toString n) = some n then some ⟨n, h⟩ else none

theorem Width.carrier (w : Width d) : val d (ty w.n) = BitVec w.n :=
  (P d).word_width _ w.found Fin.elim0

def Width.get (w : Width d) := cast (w.carrier d)
def Width.put (w : Width d) := cast (w.carrier d).symm

def usingName (k : Key) (a : Ty 0) (x : val d a) : Op d := ⟨k[0]!, k[1]!, a, x⟩

/-- Transport only occurrences of the scalar carriers in the Num catalogue. -/
def scalar? : (a : Ty 0) → Option (PLift (val d a = @Val _ Numbers.Emitted.Native.D Fin.elim0 a))
  | .arr a b => do
    let ⟨h⟩ ← scalar? a
    let ⟨k⟩ ← scalar? b
    return ⟨congrArg₂ (fun x y : Type => x → y) h k⟩
  | a => if h : a = .nat ∨ a = Scalar.integer ∨ a = Scalar.numeral then
      some ⟨by rcases h with rfl | rfl | rfl <;> rfl⟩ else none

def basic : List (Op d) :=
  let nums := (Numbers.Emitted.Arithmetic.operations (isa t)).filterMap fun e => do
    guard (e.name == "semiring_1_class.of_nat" || (Assertions.digitNames t).contains e.name)
    let ⟨h⟩ ← scalar? d e.ty
    return usingName d e.key e.ty (cast h.symm e.value)
  let ns := if isa t then ["List", "list.Nil"] else ["list", "NIL"]
  let cs := if isa t then ["List", "list.Cons"] else ["list", "CONS"]
  [usingName d ns bits ([] : List Bool), usingName d cs (.arr .bool (bits.arr bits)) List.cons] ++ nums

variable (w v u : Width d)
local infixr:60 " ⟶ " => Ty.arr

def single : List (Op d) := Id.run do
  let a := ty w.n
  let get := w.get d
  let put := w.put d
  let entry := fun h l => usingName d (if isa t then l else h)
  let word := fun h l => entry ["words", h] l
  let unary := fun (f : BitVec w.n → BitVec w.n) x => put (f (get x))
  let binary := fun (f : BitVec w.n → BitVec w.n → BitVec w.n) x y => put (f (get x) (get y))
  let arith := fun (r : Arithmetic) (h : String) (l : Key) => word h l (a ⟶ a ⟶ a) (binary r.run)
  let bitwise := bitOps.map fun e =>
    let key := Assertions.bitName (isa t) e
    match e with
    | .neg => usingName d key (a ⟶ a) (unary BitVec.not)
    | .logic o => usingName d key (a ⟶ a ⟶ a) (binary o.run)
    | .shift o => usingName d key (a ⟶ .nat ⟶ a) (fun x i => put (o.run (get x) i))
  let rest : List (Op d) := if isa t then
    [⟨"Generic_set_bit", "set_bit", a ⟶ .nat ⟶ .bool ⟶ a, fun x i b => put (setBit (get x) i b)⟩,
     ⟨"Num", "numeral_class.numeral", Scalar.numeral ⟶ a,
       fun n => put (.ofNat w.n (Numbers.Emitted.Arithmetic.fromDigit n))⟩,
     ⟨"Bit_Operations", "semiring_bits_class.bit", a ⟶ .nat ⟶ .bool, fun x i => (get x).getLsbD i⟩,
     ⟨"Word", "word_rotl", .nat ⟶ a ⟶ a, fun i x => put ((get x).rotateLeft i)⟩,
     ⟨"Word", "word_rotr", .nat ⟶ a ⟶ a, fun i x => put ((get x).rotateRight i)⟩,
     ⟨machine t, "size_test_fn", a ⟶ .nat, fun _ => w.n⟩]
    else
    [⟨"words", "n2w", .nat ⟶ a, fun x => put (.ofNat w.n x)⟩,
     ⟨"words", "word_lsb", a ⟶ .bool, fun x => (get x).getLsbD 0⟩,
     ⟨"fcp", ":+", .nat ⟶ .bool ⟶ a ⟶ a, fun i b x => put (setBit (get x) i b)⟩,
     ⟨"words", "word_bit", .nat ⟶ a ⟶ .bool, fun i x => (get x).getLsbD i⟩,
     ⟨"words", "word_rol", a ⟶ .nat ⟶ a, fun x i => put ((get x).rotateLeft i)⟩,
     ⟨"words", "word_ror", a ⟶ .nat ⟶ a, fun x i => put ((get x).rotateRight i)⟩]
  return bitwise ++ rest ++
    [arith .plus "word_add" ["Groups", "plus_class.plus"],
     arith .minus "word_sub" ["Groups", "minus_class.minus"],
     arith .times "word_mul" ["Groups", "times_class.times"],
     arith .unsignedDivide "word_div" ["Rings", "divide_class.divide"],
     arith .signedDivide "word_quot" ["Signed_Division", "signed_divide_class.signed_divide"],
     word "word_2comp" ["Groups", "uminus_class.uminus"] (a ⟶ a) (unary BitVec.neg),
     word "word_msb" ["Most_significant_bit", "msb_class.msb"] (a ⟶ .bool) (fun x => (get x).msb),
     word "word_len" ["Nat", "size_class.size"] (a ⟶ .nat) (fun _ => w.n),
     entry ["bool", "the_value"] ["Pure", "type"] (itself (ind w.n)) (),
     ⟨machine t, "size_itself", itself (ind w.n) ⟶ .nat, fun _ => w.n⟩,
     entry ["integer_word", "w2i"] ["Word", "ring_1_class.signed"] (a ⟶ int) (fun x => (get x).toInt),
     entry ["integer_word", "i2w"] ["Int", "ring_1_class.of_int"] (int ⟶ a) (fun x => put (.ofInt w.n x)),
     entry ["bitstring", "v2w"] ["Reversed_Bit_Lists", "of_bl"] (bits ⟶ a) (fun xs => put (ofBl w.n xs)),
     entry ["bitstring", "w2v"] ["Reversed_Bit_Lists", "to_bl"] (a ⟶ bits) (fun x => toBl (get x))]

def multiple : List (Op d) :=
  let a := ty w.n
  let b := ty v.n
  let src := w.get d
  let put := v.put d
  let backend := d.prepared.backend
  let two := fun h l => usingName d (if isa t then ["Word", l] else ["words", h])
  [two "sw2sw" "ring_1_class.signed" (a ⟶ b) (fun x => put ((src x).signExtend v.n)),
   two "w2w" "semiring_1_class.unsigned" (a ⟶ b) (fun x => put ((src x).setWidth v.n))] ++
  if isa t then
    [⟨"Word", "slice", .nat ⟶ a ⟶ b, fun i x => put (.extractLsb' i v.n (src x))⟩,
     ⟨"Lem", "word_update", a ⟶ .nat ⟶ .nat ⟶ b ⟶ a,
        fun x lo hi y => w.put d (backend.update (src x) lo hi (v.get d y))⟩]
  else
    [⟨"words", "word_extract", .nat ⟶ .nat ⟶ a ⟶ b, fun hi lo x => put (backend.extract v.n lo hi (src x))⟩,
     ⟨"words", "bit_field_insert", .nat ⟶ .nat ⟶ b ⟶ a ⟶ a,
        fun hi lo y x => w.put d (backend.update (src x) lo hi (v.get d y))⟩]

def cat : Op d :=
  usingName d (if isa t then ["Word", "word_cat"] else ["words", "word_concat"])
    (ty w.n ⟶ ty v.n ⟶ ty u.n) (fun x y => u.put d (Word.concat u.n (w.get d x) (v.get d y)))

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
