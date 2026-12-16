module

import Silmaril.Prelude.ValueFamily.Metadata
import Silmaril.Prelude.ValueFamily.Transport
import Silmaril.Prelude.ValueFamily.Layout

/-! # Independent tags, representations, and limits of inference -/

namespace Silmaril.ValueFamily.Examples

-- Unbounded tags, only one readable field and one alternative representation.
inductive Counters
instance : Family Counters := ⟨Nat, fun _ => Nat⟩
instance : ProjectField Nat Counters (7 : Nat) := ⟨id⟩
instance : ProjectFieldTo Nat Counters (7 : Nat) String := ⟨toString⟩
example : projectField Counters (7 : Nat) (3 : Nat) = (3 : Nat) := rfl
example : True := by
  fail_if_success have _ : Intersection Nat Counters := inferInstance
  trivial

-- Two arms with exactly the same image. Recovery works even on the "wrong" arm.
inductive Alias
instance : Family Alias := ⟨Bool, fun _ => Nat⟩
instance : Union Nat Alias := ⟨fun _ x => x⟩
instance : KnownArm Nat Alias := ⟨fun _ => some, fun _ _ => rfl⟩
instance : GetTag Nat Alias := ⟨fun _ => false⟩
example : InjectVariant Nat Alias true := inferInstance
example : KnownArm.recover? (F := Alias) true (inject Alias false (8 : Nat) : Nat) = some (8 : Nat) := rfl
example : ¬LawfulTag Nat Alias := by
  intro h
  exact Bool.noConfusion (h.getTag_inject true (8 : Nat))

-- The second family shares Bool tags with Alias, but has different payloads.
inductive Message
instance : Family Message := ⟨Bool, fun t => cond t UInt32 Unit⟩
inductive Flipped
instance : Family Flipped := ⟨Bool, fun t => El Message (!t)⟩

def flip : Reindex Flipped Message where
  tags := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  values _ := Equiv.refl _

example : (flip.trans flip.symm).tags false = false := rfl
example : (Reindex.refl Message).tags true = true := rfl
example : (flip.symm.payloads ⟨true, (42 : UInt32)⟩).2 = (42 : UInt32) := rfl

abbrev frame := Payload Message
abbrev view : frame ≃ Payload Flipped := flip.payloads.symm
instance : Union frame Flipped := Union.ofEquiv (F := Flipped) view
instance : GetTag frame Flipped := GetTag.ofEquiv (F := Flipped) view
instance : Variant frame Flipped := Variant.ofEquiv (F := Flipped) view
instance : Coproduct frame Flipped := Coproduct.ofEquiv (F := Flipped) view
instance : DecidableEq (Tag Flipped) := inferInstanceAs (DecidableEq Bool)
example : LawfulTag frame Flipped := inferInstance
example : KnownArm frame Flipped := inferInstance
example : CheckTag frame Flipped true := inferInstance
example : (flip.payloads ⟨false, (42 : UInt32)⟩).1 = true := rfl
example (f : Tuple Flipped) : flip.tuples.symm (flip.tuples f) = f := flip.tuples.symm_apply_apply f

-- A reserved flag must stay clear. Its tuple cannot be freely constructed.
inductive Reserved
instance : Family Reserved := ⟨Unit, fun _ => Bool⟩
instance : Intersection Unit Reserved := ⟨fun _ _ => false⟩
instance reserved : PartialProduct Unit Reserved where
  assemble? f := if false = f () then some () else none
  project_assemble? f _ h t := by
    split at h
    · rename_i eq; cases t; exact eq
    · cases h
  assemble?_project _ := rfl

example : reserved.assemble? (fun _ => true) = none := rfl
example : reserved.assemble? (fun _ => false) = some () := rfl
example (p : Product Unit Reserved) : False := Bool.noConfusion (p.project_assemble (fun _ => true) ())

-- Same family, unrestricted carrier.
instance : Intersection Bool Reserved := ⟨fun _ x => x⟩
instance : Product Bool Reserved := ⟨fun f => f (), fun _ _ => rfl, fun _ => rfl⟩
example : PartialProduct Bool Reserved := inferInstance
example : ProjectField Bool Reserved () := inferInstance

inductive Zero
instance : Family Zero := ⟨Empty, fun _ => Nat⟩
instance : Intersection Unit Zero := ⟨fun t => Empty.elim t⟩
instance : Product Unit Zero := ⟨fun _ => (), fun _ t => Empty.elim t, fun _ => rfl⟩
example (x : Payload Zero) : False := Empty.elim x.1

-- Uninhabited payload, inhabited carrier. No total arm decoder is required.
inductive Impossible
instance : Family Impossible := ⟨Unit, fun _ => Empty⟩
instance : Union Unit Impossible := ⟨fun _ a => Empty.elim a⟩
instance : KnownArm Unit Impossible := ⟨fun _ _ => none, fun _ a => Empty.elim a⟩
example (d : Unit → El Impossible ()) : False := Empty.elim (d ())

-- Duplicate labels still allow ordered lookup. They cannot address either arm by name.
instance : Labels Alias := ⟨fun _ => some "same"⟩
instance : Ordered Alias where
  count := 2
  toFin t := cond t 1 0
  fromFin i := i == 1
  from_to t := by cases t <;> rfl
  to_from i := by revert i; decide
example : TagOrder.InOrder Alias := TagOrder.induced_inOrder Alias
example : (Ordered.equivFin Alias true).val = 1 := rfl
example : Finite (Tag Alias) := (FiniteTags.iff_finite Alias).mp inferInstance
example : Nonempty (Tag Alias ≃ Fin 2) := Cardinality.nonempty_equivFin Alias

abbrev reversed : Ordered Alias :=
  ⟨2, fun t => cond t 0 1, fun i => i == 0, by intro t; cases t <;> rfl, by decide⟩

example : ¬@TagOrder.InOrder _ Alias _ _ (@instTagOrderOfOrdered _ Alias _ reversed) := by
  intro h
  exact (by decide : ¬1 ≤ (0 : Nat)) ((h false true).mpr (by decide +kernel))

instance : Intersection (Nat × Nat) Alias := ⟨fun t x => cond t x.2 x.1⟩
example : Struct (Nat × Nat) Alias := inferInstance
-- Repeat one finite field over an unbounded vocabulary.
abbrev repeated : Intersection (Nat × Nat) Counters :=
  Intersection.reindex (F := Alias) Counters (fun _ => true) (fun _ => id)
example : repeated.project (19 : Nat) (3, 5) = (5 : Nat) := rfl
example (r : NameRef Alias "same") : False :=
  Bool.noConfusion ((r.unique true rfl).trans (r.unique false rfl).symm)

-- Another interpretation of Bool uses an external sparse index or a name.
instance : Positions Message := ⟨fun t => cond t (some 12) none⟩
instance : Labels Message := ⟨fun t => cond t none (some "ack")⟩
example : ExactlyOne Message := by intro t; cases t <;> decide +kernel

-- Correspondence with an ordinary scalar member under any ABI.
inductive Sequence
instance : Family Sequence := ⟨Unit, fun _ => UInt64⟩
instance : Ordered Sequence := ⟨1, fun _ => 0, fun _ => (), fun _ => rfl, fun i => by omega⟩
instance : Labels Sequence := ⟨fun _ => some "seq"⟩
abbrev slot := CReflect.Slots.single "seq" UInt64
instance : SlotMap Sequence slot := ⟨rfl, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩
example : ¬SlotMap Sequence (.single "status" UInt64) := by
  intro bad
  exact (by decide : "seq" ≠ "status") (bad.label_eq () "seq" rfl)
example : True := by
  fail_if_success have _ : Intersection UInt64 Sequence := inferInstance
  trivial

open ScalarABI (CScalar)
variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

abbrev node : LayoutTree.Tree CScalar := .named "seq" (treeIn abi UInt64)
abbrev record : CReflect.Binding (.record UInt64 slot) (.record .struct true 1 fun _ => node abi) :=
  .record ⟨true, fun _ => node abi, rfl, fun _ => rfl⟩
def refs : (record abi).Providers (.explicit abi) := fun _ => .explicit abi (T := UInt64)

example : (SlotMap.provider Sequence (record abi) 0 (refs abi) ()).matches
    (SlotMap.field Sequence (record abi) 0 ()).node :=
  SlotMap.provider_matches Sequence (record abi) 0 (refs abi) (T := UInt64) ⟨rfl, fun _ => rfl⟩ ()

end Silmaril.ValueFamily.Examples
