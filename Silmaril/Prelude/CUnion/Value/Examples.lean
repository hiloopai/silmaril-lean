module

public import Silmaril.Prelude.CUnion.Examples
public import Silmaril.Prelude.ValueFamily.Layout
public import Silmaril.Prelude.ValueFamily.Transport
import Silmaril.Prelude.CReflect.Thms
import Silmaril.Prelude.CUnion.Derive

/-! Semantic alternatives of the inductive, independent of the C discriminator. -/

@[expose] public section
namespace Silmaril.CUnion.Value.Examples
open CUnion.Examples ValueFamily CReflect

example (t : Cell.VariantTag) : Cell.variantAt (Cell.variantIndex t) = t := rfl
example (i : Fin 2) : Cell.variantIndex (Cell.variantAt i) = i := rfl
example : Cell.variantIndex .bytes = 1 := rfl
example : Cell.tagValue (Cell.variantIndex .bytes) = 7 := rfl
example : Qualified.Message.variantIndex Qualified.Message.VariantTag.a.b = 0 := rfl
example : Qualified.Message.variantIndex Qualified.Message.VariantTag.c.b = 1 := rfl
example : Qualified.Message.variantIndex .«a.b» = 2 := rfl
example : True := by
  fail_if_success have : Number.VariantTag := Cell.VariantTag.bytes
  trivial

abbrev F := Cell.VariantFamily

def labelAt {Fam : Type} [FamilyClass Fam] [OrderedFamilyClass Fam] [LabelsFamilyClass Fam]
    (f : Fam) (i : Fin (Ordered.count f)) := label? f (fromFin f i)

example : labelAt F (1 : Fin 2) = some "bytes" := rfl
example : Named F := Cell.variantLabels.1
example : UniqueLabels Qualified.Message.VariantFamily := Qualified.Message.variantLabels.2

example : StoredTags.tags (F := F) (Code := UInt16) = Cell.tags := rfl
example (x : Cell) :
    (StoredTags.tags (F := F) (Code := UInt16)).value (toFin F (getTag F x)) =
      Cell.tagValue (Cell.variant x) := rfl
example : True := by
  fail_if_success have : HasCName Cell := inferInstance
  fail_if_success have : HasCName F := inferInstance
  fail_if_success have : StoredTags F UInt8 := inferInstance
  fail_if_success have : StoredTags Number.VariantFamily UInt16 := inferInstance
  trivial

example : El F Cell.VariantTag.bytes = (UInt32 × CUnion.Examples.Pointer) := rfl
example : label? F Cell.VariantTag.bytes = some "bytes" := rfl
example : position? F Cell.VariantTag.bytes = some 1 := rfl
example : SlotMap F (shapeOf Cell).variants := inferInstance
example (t : Tag F) : SlotMap.index F (shapeOf Cell).variants t = Cell.variantIndex t := rfl
example (x : Cell) : Cell.variantIndex (getTag F x) = Cell.variant x := rfl
example (x : Number) : CheckTag.check (F := F) (t := Cell.VariantTag.bytes) (Cell.numeric x) = false := rfl
example (x : Number) : KnownArm.recover? (F := F) Cell.VariantTag.bytes (Cell.numeric x) = none := rfl
example : InjectVariantFrom Cell F Cell.VariantTag.bytes (UInt32 × CUnion.Examples.Pointer) :=
  inferInstanceAs (InjectVariant Cell F Cell.VariantTag.bytes)
example (n : UInt32) (p : CUnion.Examples.Pointer) :
    (inject F Cell.VariantTag.bytes (n, p) : Cell) = Cell.bytes n p := rfl

example : Cell ≃ Payload F := Coproduct.equiv (F := F) (T := Cell)
example : (SlotMap.variant? F (bindingOf Cell) Cell.VariantTag.bytes).map (·.path) =
    some [1,1] := rfl
example : ((bindingOf Cell).tag?).map (·.path) = some [0] := rfl
example (n : UInt32) (p : CUnion.Examples.Pointer) :
    (Cell.reflectedFields (toFin F Cell.VariantTag.bytes)).get (n, p) (1 : Fin 2) = p := rfl

theorem field_fits {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
    (t : Tag F) (i : ((shapeOf Cell).fields (SlotMap.index F (shapeOf Cell).variants t)).Index) :
    ((bindingIn abi Cell).field (Cell.variantIndex t) i).Fits (layoutIn abi Cell) := by
  rw [← HasLayoutTreeIn.layout_eq (abi := abi) (T := Cell)]
  exact (bindingIn abi Cell).field_fits _ i

theorem split_join (s : Payload F) : unpack F (pack F s : Cell) = s :=
  LawfulVariant.unpack_pack s

theorem join_split (x : Cell) : pack F (unpack F x) = x :=
  Coproduct.inject_unpack x

example : El Event.VariantFamily Event.VariantTag.endOfStream = Unit := rfl
example : (inject Event.VariantFamily Event.VariantTag.endOfStream () : Event) = .endOfStream := rfl
example : El Binders.VariantFamily Binders.VariantTag.repeated = (UInt8 × UInt16 × UInt8 × UInt32) := rfl

@[c_union c_tag = "answer" layout = ScalarABI.Target.i386SysV tags = Arm c_typedef = "Answer"]
private inductive Result where
  | mk (n : UInt32)
  | VariantTag (n : UInt32)
  | done

example : cNameOf Result.VariantFamily = .union (.named "answer") (some "Answer") := rfl
example : CName.Agrees Result Result.VariantFamily := inferInstance
example : Result.variantIndex Result.Arm.mk = 0 := rfl
example : Result.variantIndex .VariantTag = 1 := rfl

example (n : UInt32) :
    KnownArm.recover? (F := Result.VariantFamily) Result.Arm.mk (Result.VariantTag n) = none := rfl

abbrev Callback := CLayout.Ranked .pointer (UInt32 → UInt32)

@[c_union tagged UInt8 (after = 9, before = 4) c_typedef = "Handler" c_anonymous]
inductive Handler where
  | before (f : Callback)
  | after (f : Callback)

example : cNameOf Handler = .struct .anonymous (some "Handler") := rfl
example : CName.Agrees Handler Handler.VariantFamily := inferInstance
example : True := by
  fail_if_success have : HasCName Handler.VariantTag := inferInstance
  fail_if_success have : HasCName Handler.payload := inferInstance
  fail_if_success have : DecidableEq Callback := inferInstance
  trivial

theorem recover_callback (t : Handler.VariantTag) (f : El Handler.VariantFamily t) :
    KnownArm.recover? (F := Handler.VariantFamily) t
      (inject Handler.VariantFamily t f : Handler) = some f :=
  KnownArm.recover_inject (T := Handler) (F := Handler.VariantFamily) t f

end Silmaril.CUnion.Value.Examples
