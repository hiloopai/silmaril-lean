module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Branches

/-! # Qualified kernel operations at their linked Word types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields typeFields bodyFields readBody)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {a b : Ty 0} (c : Linked.Certificate d)

abbrev isa (t : Surface.Target) := t == .isabelle

def shape : Ty 0 → Fields
  | .arr a b => "arr" :: shape a ++ shape b
  | .named ⟨["Num"], "int", 0, 0⟩ .. => ["int"]
  | .named ⟨["Num"], "natural", 0, 0⟩ .. => ["nat"]
  | .named ⟨["Num"], "int32", 0, 0⟩ .. => typeFields Numbers.FixedTypes.int32
  | .named ⟨["Num"], "int64", 0, 0⟩ .. => typeFields Numbers.FixedTypes.int64
  | x => Printed.types false x

def bitName (i : Bool) (o : BitOp) : Key :=
  if i then match o with
    | .neg => ["Bit_Operations", "ring_bit_operations_class.not"]
    | .logic .land => ["Bit_Operations", "semiring_bit_operations_class.and"]
    | .logic .lor => ["Bit_Operations", "semiring_bit_operations_class.or"]
    | .logic .lxor => ["Bit_Operations", "semiring_bit_operations_class.xor"]
    | .shift .left => ["Bit_Shifts_Infix_Syntax", "semiring_bit_operations_class.shiftl"]
    | .shift .right => ["Bit_Shifts_Infix_Syntax", "semiring_bit_operations_class.shiftr"]
    | .shift .arithmetic => ["Bit_Shifts_Infix_Syntax", "sshiftr"]
  else ["words", match o with
    | .neg => "word_1comp" | .logic .land => "word_and" | .logic .lor => "word_or"
    | .logic .lxor => "word_xor" | .shift .left => "word_lsl" | .shift .right => "word_lsr"
    | .shift .arithmetic => "word_asr"]

def fixedOp (large : Bool) (o : BitOp) : Symbol := if large then .int64 o else .int32 o

def fixedTy (large : Bool) (o : BitOp) : Ty 0 := o.ty (if large then Numbers.FixedTypes.int64 else Numbers.FixedTypes.int32)

inductive Role : Ty 0 → Type where
  | word {a : Ty 0} (k : String) (u : Export (world d) ["Word", k] ⟨0, a⟩) : Role a
  | fixed (large : Bool) (o : BitOp) (u : Export (world d) (fixedOp large o).key ⟨0, fixedTy large o⟩)
      (job : Agreement.supplied d (fixedOp large o)) : Role (fixedTy large o)
  | eq (a : Ty 0) (i : DecidableEq (val d a)) : Role (Basic.cmpTy a)
  | none (a : Ty 0) : Role (opt a)
  | some (a : Ty 0) : Role (a.arr (opt a))
  | ctor : Role Linked.makeTy
  | nil : Role bits
  | cons : Role (.arr .bool (bits.arr bits))
  | pair : Role (.arr .bool (bits.arr signed))
  | neg : Role (.arr .bool .bool)

variable (C : Linked.Ctors d c.shapes)

def Role.key (i : Bool) : {a : Ty 0} → Role d a → Key
  | _, .word k _ => [Printed.word i, k]
  | _, .fixed _ o .. => bitName i o
  | _, .eq .. => Printed.name i .eq
  | _, .none .. => Printed.name i .none
  | _, .some .. => if i then ["Option", "option.Some"] else ["option", "SOME"]
  | _, .ctor => [Printed.word i, if i then "bitSequence.BitSeq" else "BitSeq"]
  | _, .nil => if i then ["List", "list.Nil"] else ["list", "NIL"]
  | _, .cons => if i then ["List", "list.Cons"] else ["list", "CONS"]
  | _, .pair => Printed.name i .pair
  | _, .neg => if i then ["HOL", "Not"] else ["bool", "~"]

def given {k} (u : Export (world d) k ⟨0, a⟩) : Linked.T0 d a :=
  Linked.Template.use ⟨mono u, (rfl : eval d (mono u) = _)⟩

def Role.template : {a : Ty 0} → Role d a → Linked.T0 d a
  | _, .word _ u => given d u
  | _, .fixed _ _ u _ => given d u
  | _, .eq a i => @Linked.cmpNat _ _ d _ _ c.exports a i
  | _, .none a => Linked.no d _ C a
  | _, .some a => Linked.yes d _ C a
  | _, .ctor => Linked.ctor d _ C
  | _, .nil => Linked.Template.nil
  | _, .cons => Linked.Template.lists (Lists.cons .bool) List.cons (fun ρ => @Lists.eval_cons (D d) _ _ _ _ ρ _)
  | _, .pair => Linked.Template.data (Data.pair .bool bits) Prod.mk (fun ρ => @Data.eval_pair (D d) _ _ _ _ ρ _ _)
  | _, .neg => Linked.complement d

def roles : List (Σ a, Role d a) :=
  let compact : List (Σ a, Role d a) :=
    [⟨_, .nil⟩, ⟨_, .cons⟩, ⟨_, .pair⟩, ⟨_, .ctor⟩, ⟨_, .neg⟩,
     ⟨_, .none .nat⟩, ⟨_, .some .nat⟩, ⟨_, .none seq⟩, ⟨_, .some seq⟩]
  let tests := [Ty.bool, .nat, Scalar.natural, Scalar.int, int, Numbers.FixedTypes.int32,
    Numbers.FixedTypes.int64, seq, bits, signed, opt seq]
  let eqs := tests.filterMap fun a => do
    let i ← dec? d c.shapes a
    return (⟨_, .eq a i⟩ : Σ a, Role d a)
  let fixed := [true, false].flatMap fun b => bitOps.filterMap fun o => do
    let e := fixedOp b o
    let u ← Schemas.lookup d e.key ⟨0, fixedTy b o⟩
    if h : Agreement.supplied d e then return (⟨_, .fixed b o u h⟩ : Σ a, Role d a) else none
  compact ++ eqs ++ fixed

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
