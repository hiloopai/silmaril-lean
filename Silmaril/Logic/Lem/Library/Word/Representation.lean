module

public import Silmaril.Logic.Lem.Library.Word.Sequence
public import Silmaril.Logic.Lem.Library.Structural.Views
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

/-! # Recover the independent sequence representation from allocated Lem datatypes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Representation
open Core
open Silmaril.Logic.Lem.Datatype
open Silmaril.Logic.Lem.Datatype.Adapter (Schema Prepared anchor)

abbrev maybeHead := Structural.Maybe.head
abbrev header (old : List TypeCtor) : Header := ⟨["Word"], ["bitSequence"], 0, 0, old⟩
abbrev maybeGroup := Structural.Maybe.group
abbrev bitSequence : Ty 0 := (header []).self anchor (0 : Fin 1)

def group (old : List TypeCtor) (mem : maybeHead ∈ old) : Group (header old) :=
  ⟨fun _ => .variant ["BitSeq"] fun _ => Layout.ofList
    [.atom ⟨.named maybeHead (fun _ => .lit 0) (fun _ => .nat), mem, fun _ => trivial⟩,
     .atom ⟨.bool, trivial⟩, .atom ⟨.list .bool, trivial⟩]⟩

abbrev natEnv : TyEnv 1 := fun _ => ⟨Nat, 0⟩

def fields : BitSeq ≃ Option Nat × Bool × List Bool where
  toFun x := (x.len, x.sign, x.low)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {D : TypeModel} {old prior : List TypeCtor} {mem : maybeHead ∈ old}

def lengthEquiv (h : (maybeGroup prior).Realizes D) :
    Option Nat ≃ (D.interpret maybeHead anchor natEnv).carrier :=
  (Structural.Maybe.view h natEnv).symm.trans (Equiv.cast
    (congrArg (fun sizes => (D.interpret maybeHead sizes natEnv).carrier) (funext fun i => i.elim0)))

abbrev args (old : List TypeCtor) (mem : maybeHead ∈ old) : Fin 3 → Ty 0 :=
  (group old mem).args anchor (0 : Fin 1) (0 : Fin 1)

def arguments (h : (maybeGroup prior).Realizes D) (mem : maybeHead ∈ old) :
    BitSeq ≃ @Curried.Args _ D _ Fin.elim0 (args old mem) :=
  (fields.trans ((lengthEquiv h).prodCongr (Equiv.refl _))).trans
    (Payload.equiv Fin.elim0 (args old mem)).symm

def equiv (h : (maybeGroup prior).Realizes D) (g : (group old mem).Realizes D) :
    BitSeq ≃ @Val 0 D Fin.elim0 bitSequence :=
  ((arguments h mem).trans (Equiv.uniqueSigma (fun _ : Fin 1 =>
    Curried.Args Fin.elim0 (args old mem))).symm).trans (g.out anchor Fin.elim0 (0 : Fin 1)).symm

theorem equiv_ctor (h : (maybeGroup prior).Realizes D) (g : (group old mem).Realizes D) (x : BitSeq) :
    equiv h g x = g.make anchor Fin.elim0 (0 : Fin 1) (0 : Fin 1) (arguments h mem x) := rfl

/-- The payload (including the Maybe tag) is recovered exactly from the
actual constructor, even for unclean or zero-length representations. -/
theorem read_ctor (h : (maybeGroup prior).Realizes D) (g : (group old mem).Realizes D) (x : BitSeq) :
    (equiv h g).symm (g.make anchor Fin.elim0 (0 : Fin 1) (0 : Fin 1) (arguments h mem x)) = x :=
  (equiv h g).symm_apply_apply x

structure Shapes (D : TypeModel) where
  prior : List TypeCtor
  old : List TypeCtor
  mem : maybeHead ∈ old
  maybeLaw : (maybeGroup prior).Realizes D
  sequenceLaw : (group old mem).Realizes D

def Shapes.iso (s : Shapes D) : BitSeq ≃ @Val 0 D Fin.elim0 bitSequence :=
  equiv s.maybeLaw s.sequenceLaw

/-- Compare entire schemas, including tag order and ordered argument types.
Obtain realization from preparation. No operation equations are inputs. -/
abbrev UniqueAt (P : Prepared) (schema : Schema) : Prop :=
  (∀ f ∈ P.families, f.schema.header.modulePath = schema.header.modulePath →
    f.schema.header.names = schema.header.names → f.schema = schema) ∧
  ∀ f ∈ P.indexed, f.schema.header.modulePath = schema.header.modulePath →
    f.schema.header.names ≠ schema.header.names

structure Recognized (P : Prepared) extends Shapes P.types where
  maybeSchema : UniqueAt P ⟨_, maybeGroup prior⟩
  sequenceSchema : UniqueAt P ⟨_, group old mem⟩

def discover? (P : Prepared) : Option (Recognized P) := do
  let m ← P.families.attach.find? fun a => a.val.first == ["Maybe","maybe"]
  let s ← P.families.attach.find? fun a => a.val.first == ["Word","bitSequence"]
  let prior := m.val.schema.header.old
  let old := s.val.schema.header.old
  if mem : maybeHead ∈ old then
    if h : m.val.schema = ⟨_, maybeGroup prior⟩ ∧ s.val.schema = ⟨_, group old mem⟩ then
      let law (f : Schema) := f.group.Realizes P.types
      if both : UniqueAt P ⟨_, maybeGroup prior⟩ ∧ UniqueAt P ⟨_, group old mem⟩ then
        return ⟨⟨prior, old, mem, (congrArg law h.1).mp (P.realizes m.val m.property),
          (congrArg law h.2).mp (P.realizes s.val s.property)⟩, both.1, both.2⟩
  none

end Silmaril.Logic.Lem.Library.Word.Representation
