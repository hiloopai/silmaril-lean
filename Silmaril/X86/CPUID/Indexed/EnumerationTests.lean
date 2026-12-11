module

public import Silmaril.X86.CPUID
public import Silmaril.X86.CPUID.Specs.Examples.Thms

/-! Policy admission, discovery, and the bits of raw replies can disagree. -/
namespace Silmaril.X86.CPUID.EnumerationTests

open Specs

private def seven : QueryPolicy where
  subleaves l := if l == 7 then .upTo 1 else if l == 0 then .ignored else .absent

private def bounds : Maxima := ⟨7, none⟩

private def structured (last bits : UInt32) : CPUIDImplementation :=
  ⟨seven.complete bounds fun q =>
    ⟨if q.leaf == 0 then 7 else if q.subleaf == 0 then last else bits, 0, 0, 0⟩⟩

example (last bits : UInt32) :
    Lawful seven bounds (fun _ => .zero) (structured last bits).result := by
  apply QueryPolicy.complete_lawful <;> first | rfl | exact fun h => Bool.noConfusion h

example : ¬ EnumerationConsistent seven (structured 0 1).result :=
  fun h => Bool.noConfusion (h ⟨7, 1⟩ rfl)

example : EnumerationConsistent seven (structured 1 1).result := by
  apply EnumerationConsistent.of_leaves
  · intro i h; exact h
  · intro i h; exact Bool.noConfusion h

private def sha512 (c : CPUIDImplementation) :=
  (c.page? seven ⟨7, 1⟩).bind (·.flag? .intel "sha512")

example : ((structured 0 1).policyPage? seven ⟨7, 1⟩).bind (·.flag? .intel "sha512") =
    some true := by decide
example : sha512 (structured 0 1) = none := rfl
example : sha512 (structured 0 0) = none := rfl
example : FeatureWord.leaf7Sub1Eax.coord.supported seven (structured 0 1).result = false := rfl
example : sha512 (structured 1 1) = some true := by decide
example : sha512 (structured 1 0) = some false := by decide
example : possibleBit (· = (structured 1 1).result) seven FeatureWord.leaf7Sub1Eax.coord 0 true :=
  ⟨_, rfl, rfl, rfl⟩

-- Hide a discovery record without replacing the raw reply.
private def noSevenRoot : QueryPolicy :=
  { seven with subleaves := fun l => if l == 7 then .sparse [1] else seven.subleaves l }
example : (structured 1 1).page? noSevenRoot ⟨7, 1⟩ = none := rfl

-- The existing synthetic Haswell tables omit XSAVE and the 0DH.3 mask.
-- Neither bit value has a witness for either fixed bundle.
example (b : Bool) : ((Examples.cpu b).policyPage? Examples.policy ⟨0xd, 3⟩).isSome := rfl
example (b : Bool) : (Examples.cpu b).page? Examples.policy ⟨0xd, 3⟩ = none := by
  cases b <;> rfl
example (b : Bool) : ¬ EnumerationConsistent Examples.policy (Examples.cpu b).result :=
  fun h => by cases b <;> exact Bool.noConfusion (h ⟨0xd, 3⟩ rfl)

example (b v : Bool) :
    ¬ possibleBit (· = (Examples.cpu b).result) Examples.policy ⟨⟨0xd, 3⟩, .eax⟩ 0 v :=
  possibleBit_unsupported (by intro d h; subst d; cases b <;> rfl)

-- The partial v2 constraints allow other observations of these fields.
-- This witness is solely about the selected masks and query availability.
private def otherV2 : Oracle := fun q =>
  let w := (Examples.cpu true).result q
  if q.leaf == 1 then { w with ecx := w.ecx ||| 0x04000000 }
  else if q == ⟨0xd, 0⟩ then { w with eax := 0xb }
  else if q == ⟨0xd, 3⟩ then { w with eax := 64 }
  else w

example : possibleBit (haswellV2.satisfies Examples.policy) Examples.policy ⟨⟨0xd, 3⟩, .eax⟩ 6 true :=
  ⟨otherV2, rfl, rfl, rfl⟩

private def allInputs : QueryPolicy := { subleaves := fun _ => .ignored }

-- MAX_SUBLEAF uses the whole word.
example : ((structured 0x10000 0).page? allInputs ⟨7, 0x10000⟩).isSome := rfl
example : (structured 0x10000 0).page? allInputs ⟨7, 0x10001⟩ = none := rfl

-- Synthetic user bits 2, 32, 63 and supervisor bits 11, 62.
-- Nonzero high XSS bits test the wire format, independent of current hardware.
private def stateCpu (maximum : UInt32 := 0xd) (enabled : Bool := true) : CPUIDImplementation :=
  ⟨fun q =>
    match q.leaf.toNat, q.subleaf.toNat with
    | 0, _ => ⟨maximum, 0, 0, 0⟩
    | 1, _ => ⟨0, 0, if enabled then 0x04000000 else 0, 0⟩
    | 0xd, 0 => ⟨4, 0, 0, 0x80000001⟩
    | 0xd, 1 => ⟨8, 0, 0x800, 0x40000000⟩
    | _, _ => ⟨128, 0, 0, 0⟩⟩

private def component (i : UInt32) :=
  (stateCpu).page? allInputs ⟨0xd, i⟩

example : (component 0).isSome := rfl
example : (component 1).isSome := rfl
example : (component 2).isSome := rfl
example : (component 11).isSome := rfl
example : (component 32).isSome := rfl
example : (component 62).bind (·.field? .intel "componentSize") = some 128 := by decide
example : component 3 = none := rfl
example : component 63 = none := rfl
example : component 64 = none := rfl
example : component 0xffffffff = none := rfl
example : (stateCpu 0xc).page? allInputs ⟨0xd, 2⟩ = none := rfl
example : (stateCpu 0xd false).page? allInputs ⟨0xd, 0⟩ = none := rfl
example : (stateCpu 6).page? allInputs ⟨7, 0⟩ = none := rfl
example : possibleBit (· = (stateCpu).result) allInputs ⟨⟨0xd, 62⟩, .eax⟩ 7 true :=
  ⟨_, rfl, rfl, rfl⟩

-- Even with XSAVE present, neither component mask advertises index 3.
private def noComponents : CPUIDImplementation :=
  ⟨fun q => if q.leaf == 0xd then zeroWords else (stateCpu).result q⟩

example : (noComponents.page? allInputs ⟨0xd, 0⟩).isSome := rfl
example : (noComponents.page? allInputs ⟨0xd, 1⟩).isSome := rfl
example : noComponents.page? allInputs ⟨0xd, 3⟩ = none := rfl
example : ¬ possibleBit (· = noComponents.result) allInputs ⟨⟨0xd, 3⟩, .eax⟩ 0 false :=
  possibleBit_unsupported (by intro d h; subst d; rfl)

private def hidden (leaf : UInt32) : QueryPolicy :=
  { subleaves := fun l => if l == leaf then .absent else .ignored }
private def masks (xs : List UInt32) : QueryPolicy :=
  { subleaves := fun l => if l == 0xd then .sparse xs else .ignored }

example : (structured 1 1).page? (hidden 0) ⟨7, 1⟩ = none := rfl
example : (stateCpu).page? (hidden 0) ⟨0xd, 2⟩ = none := rfl
example : (stateCpu).page? (hidden 1) ⟨0xd, 2⟩ = none := rfl
example : (stateCpu).page? (masks [0, 2]) ⟨0xd, 2⟩ = none := rfl
example : (stateCpu).page? (masks [1, 11]) ⟨0xd, 11⟩ = none := rfl
example : (stateCpu).page? (masks [0, 1]) ⟨0xd, 2⟩ = none := rfl

end Silmaril.X86.CPUID.EnumerationTests
