module

public import Silmaril.Prelude.CUnion.Defs
import Silmaril.Prelude.CUnion.Derive
meta import Lean.Elab.Command

/-! Malformed declarations must leave no partial union API. -/

inductive Msg where
  | x (v : UInt8)
  | y (v : UInt32)

/-- error: duplicate tag 7 -/
#guard_msgs in
attribute [c_union tagged UInt8 [7,7]] Msg

#check_failure Msg.variant
#check_failure Msg.payload

/-- error: tag 256 out of range for UInt8 -/
#guard_msgs in
attribute [c_union tagged UInt8 [0,256]] Msg

/-- error: tag -129 out of range for Int8 -/
#guard_msgs in
attribute [c_union tagged Int8 [-129,0]] Msg

/-- error: expected 2 tag values in constructor order -/
#guard_msgs in
attribute [c_union tagged Int16 [1]] Msg

/-- error: missing tag for 'x' -/
#guard_msgs in
attribute [c_union tagged UInt8 (y = 2)] Msg

/-- error: expected an 8, 16, 32 or 64 bit signed or unsigned integer tag -/
#guard_msgs in
attribute [c_union tagged Float [1,2]] Msg

/-- error: 'Bad.bad' requires CLayout.HasType Nat -/
#guard_msgs in
@[c_union] inductive Bad where
  | bad (x : Nat)

/-- error: c_union requires a nonempty, nonrecursive, monomorphic inductive in Type -/
#guard_msgs in
@[c_union] inductive Recursive where
  | done
  | more (r : Recursive)

/-- error: 'Dep.mk' requires independent data fields in Type -/
#guard_msgs in
@[c_union] inductive Dep where
  | mk (x : UInt8) (y : Fin x.toNat)

namespace Silmaril.CUnion.Diagnostics

public inductive PublicArms where | a.b | c.b | «a.b»

/-- error: unknown constructor 'b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (b = 31, «a.b» = 2)] PublicArms

/-- error: duplicate constructor 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (a.b = 1, a.b = 2)] PublicArms

private inductive Shadow where | b | a.b | «a.b»

/-- error: missing tag for 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (b = 1, «a.b» = 2)] Shadow

private inductive Quoted where | «a.b»

/-- error: unknown constructor 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (a.b = 2)] Quoted

public inductive Clash where | item (n : UInt8)
public def Clash.reflectedFields := 19

/-- error: name 'Silmaril.CUnion.Diagnostics.Clash.reflectedFields' already exists -/
#guard_msgs in
attribute [c_union tagged UInt8 [7]] Clash

/-- error: choose only one c_tag or c_anonymous -/
#guard_msgs in
attribute [c_union c_anonymous c_tag = "X"] PublicArms

/-- error: duplicate c_typedef -/
#guard_msgs in
attribute [c_union c_typedef = "X" c_typedef = "Y"] PublicArms

/-- error: empty c_tag -/
#guard_msgs in
attribute [c_union c_tag = ""] PublicArms

/-- error: duplicate tags option -/
#guard_msgs in
attribute [c_union tags = X tags = Y] PublicArms

/-- error: duplicate layout option -/
#guard_msgs in
attribute [c_union layout = ScalarABI.Target.i386SysV layout = ScalarABI.Target.win64] PublicArms

private inductive Late where | first | second
private def Late.VariantTag.second := 3

/-- error: name 'Silmaril.CUnion.Diagnostics.Late.VariantTag.second' already exists -/
#guard_msgs in
attribute [c_union] Late

public inductive NamedFamily where | first (v : UInt16)
public abbrev oldKey : ValueFamily.Descriptor NamedFamily "variant" := .mk
public instance (priority := high) : HasCName oldKey := ⟨.union (.named "old") none⟩

/-- error: 'Silmaril.CUnion.Diagnostics.NamedFamily.VariantFamily' already has a HasCName -/
#guard_msgs in
attribute [c_union c_tag = "new"] NamedFamily

private inductive PrivateFamily where | first
private instance (role : String) : HasCName (.mk : ValueFamily.Descriptor PrivateFamily role) :=
  ⟨.struct .unknown (some "Original")⟩

/-- error: 'Silmaril.CUnion.Diagnostics.PrivateFamily.VariantFamily' already has a HasCName -/
#guard_msgs in
attribute [c_union tagged UInt8 [6] c_anonymous] PrivateFamily

public inductive NamedCarrier where | first
private instance : HasCName NamedCarrier := ⟨.union .anonymous none⟩

/-- error: 'Silmaril.CUnion.Diagnostics.NamedCarrier' already has a HasCName -/
#guard_msgs in
attribute [c_union c_typedef = "New"] NamedCarrier

private inductive Pending where | first
private instance [Inhabited Pending] : HasCName (.mk : ValueFamily.Descriptor Pending "variant") :=
  ⟨.union (.named "reserved") none⟩

/-- error: 'Silmaril.CUnion.Diagnostics.Pending.VariantFamily' already has a HasCName -/
#guard_msgs in
attribute [c_union c_tag = "new"] Pending

private inductive StoredCarrier where | first (n : UInt16)
private abbrev carrierKey : ValueFamily.Descriptor StoredCarrier "variant" := .mk
private instance (priority := high) [ValueFamily.Family.{0,0,0} carrierKey]
    [ValueFamily.Ordered carrierKey] [ValueFamily.StoredTags carrierKey UInt8] :
    HasCName StoredCarrier := ⟨.union .anonymous none⟩

/-- error: 'Silmaril.CUnion.Diagnostics.StoredCarrier' already has a HasCName -/
#guard_msgs in
attribute [c_union tagged UInt8 [6] c_tag = "outer"] StoredCarrier

private inductive StoredFamily where | first (n : UInt16)
private abbrev familyKey : ValueFamily.Descriptor StoredFamily "variant" := .mk
private instance (priority := high) [ValueFamily.Family.{0,0,0} familyKey]
    [ValueFamily.Ordered familyKey] [ValueFamily.StoredTags familyKey UInt8] :
    HasCName familyKey := ⟨.union .anonymous none⟩

/-- error: 'Silmaril.CUnion.Diagnostics.StoredFamily.VariantFamily' already has a HasCName -/
#guard_msgs in
attribute [c_union tagged UInt8 [6] c_tag = "outer"] StoredFamily

-- Check actual declaration names (including private prefixes), even if a
-- declaration would fail to elaborate or an asynchronous task left an axiom.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for t in [``Msg, ``PublicArms, ``Shadow, ``Quoted, ``Clash, ``Late,
      ``NamedFamily, ``PrivateFamily, ``NamedCarrier, ``Pending, ``StoredCarrier, ``StoredFamily] do
    for suffix in [`variant, `reflectedArms, `payload, `tags, `tagValue, `record, `instHasType,
        `instHasNames, `instHasLayout, `instHasLayoutTree, `instHasLayoutTreeIn, `reflectedFields, `instHasShape,
        `instArmInfo, `instChildren, `instHasBinding, `instHasBindingIn, `instCTypeLike,
        `instCTypeLikeIn, `VariantFamily, `variantLabels, `VariantTag, `VariantTag.first,
        `VariantTag.rec, `variantIndex, `variantAt, `instVariantTagEq, `instVariantFamily,
        `instVariantOrder, `instVariantSlots, `instVariantLabels, `instUnion, `instGetTag,
        `instVariant, `instCoproduct, `instStoredTags, `instCName, `instVariantCName, `instCNameAgrees] do
      if t == ``Clash && suffix == `reflectedFields then continue
      if env.contains (t ++ suffix) then throwError "failed derivation left {t ++ suffix}"

attribute [c_union] NamedFamily NamedCarrier Pending
private instance : HasCName PrivateFamily := ⟨.struct (.named "separate") none⟩
attribute [c_union tagged UInt8 [6]] PrivateFamily StoredCarrier StoredFamily

example : cNameOf NamedFamily.VariantFamily = .union (.named "old") none := rfl
example : cNameOf NamedCarrier = .union .anonymous none := rfl
example : cNameOf PrivateFamily = .struct (.named "separate") none := rfl
example : cNameOf PrivateFamily.VariantFamily = .struct .unknown (some "Original") := rfl
example : cNameOf StoredCarrier = .union .anonymous none := rfl
example : cNameOf StoredFamily.VariantFamily = .union .anonymous none := rfl
example [Inhabited Pending] : cNameOf Pending.VariantFamily = .union (.named "reserved") none := rfl
example : True := by
  fail_if_success have : HasCName Pending.VariantFamily := inferInstance
  fail_if_success have : HasCName StoredCarrier.VariantFamily := inferInstance
  fail_if_success have : HasCName StoredFamily := inferInstance
  fail_if_success have : HasCName NamedFamily := inferInstance
  fail_if_success have : HasCName NamedCarrier.VariantFamily := inferInstance
  fail_if_success have : CName.Agrees PrivateFamily PrivateFamily.VariantFamily := inferInstance
  trivial

attribute [c_union tagged UInt8 (a.b = 3, b = 1, «a.b» = 2) c_typedef = "Shadow"] Shadow
example : cNameOf Shadow = .struct .unknown (some "Shadow") := rfl
example : Shadow.tagValue (Shadow.variant Shadow.b) = 1 := rfl
example : Shadow.tagValue (Shadow.variant Shadow.a.b) = 3 := rfl

end Silmaril.CUnion.Diagnostics

-- Only the runtime header is public. There is no other import exposing the tree helpers.
@[expose] public section
namespace Silmaril.CUnion.Examples

@[c_union tagged UInt8 [3, 5]]
inductive Status where
  | code (n : UInt16)
  | detail (n : UInt32)

theorem status_geometry : (treeOf Status).layout = layoutOf Status := HasLayoutTree.layout_eq

end Silmaril.CUnion.Examples
