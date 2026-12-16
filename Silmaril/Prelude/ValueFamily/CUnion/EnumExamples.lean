module

import Silmaril.Prelude.ValueFamily.CUnion.Enum
import Silmaril.Prelude.CEnum.Examples

namespace Silmaril.ValueFamily.CUnion.EnumExamples
open CEnum.Examples (Success SignedBit Step)

private abbrev F := Success.VariantFamily
private abbrev T := TaggedUnion ScalarABI.Target.x86_64SysV F Int32

example : StoredTags F Int32 := inferInstance
example : LayoutIso Success T := inferInstance
example (x : Success) : (TaggedUnion.of ScalarABI.Target.x86_64SysV F Int32 x).code = CEnum.flatten x :=
  StoredTags.encode_enum Success (CEnum.project x)
example : StoredTags.decode? F Int32 1 = none := by decide +kernel
example : StoredTags.encode SignedBit.VariantFamily Int8 SignedBit.sign = -128 := rfl
example : StoredTags Step.Tag.VariantFamily Int32 := inferInstance
example : True := by
  fail_if_success have : StoredTags F UInt32 := inferInstance
  fail_if_success have : Family (CEnum.Variants (Step String)) := inferInstance
  fail_if_success have : Family (CEnum.Variants (CEnum.Open Success)) := inferInstance
  fail_if_success have : ArmLayouts ScalarABI.Target.x86_64SysV F := inferInstance
  trivial

end Silmaril.ValueFamily.CUnion.EnumExamples
