module

import Silmaril.Prelude.CUnion.Bridge.Examples
import Silmaril.Prelude.CUnion.Bridge.Derive

/-! Independent clients, rejected policies and the limits of arm recovery. -/

namespace Silmaril.CUnion.BridgeTests
open BridgeExamples LayoutRep
open ScalarABI (Target)

def timed? (x : Sample) : Option (UInt8 × UInt64) := Sample.arms.get? 1 x

example (x : Sample) (c : UInt8) (t : UInt64) :
    timed? x = some (c, t) ↔ Sample.timed c t = x :=
  Sample.arms.get?_eq_some_iff 1 x (c, t)

example : timed? (.raw (.octet 1)) = none := rfl
example : HasLayoutRep (SampleView Target.win64) := inferInstance
example : (layoutOf Sample).size = 16 := by decide +kernel
example : (layoutIn Target.x86_64SysV Sample).size = 24 := by decide +kernel

-- These are the actual generated slots, at an arbitrary ABI.
example {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
    (p : Sample.arms.Policies (Sample.payload.layout abi))
    (h : Fixed Int8 (layoutIn abi Int8)) (i : Fin 2) (v : Sample.arms.Fields i) (b : ByteArray) :
    (Sample.unionFrame abi p h).payloadModel.valid (Sample.arms.put i v) b ↔ (p i).valid v b :=
  Sample.arms.valid_put p i v b

abbrev host := Target.x86_64SysV
abbrev hostRep := layoutRepIn host Sample

example : Selector.encode (M := layoutRepIn Target.i386SysV Sample) (.timed 4 257) =
    ⟨#[73,0,0,0,4,0,0,0,1,1,0,0,0,0,0,0]⟩ := by decide +kernel

-- The two-field arm retains its alignment gap. The nested narrow arm
-- ignores the high byte of the word and the rest of the outer union.
example : hostRep.meaningful (.timed 4 257) 9 = false := by decide +kernel
example : hostRep.meaningful (.timed 4 257) 16 = true := by decide +kernel
example : hostRep.meaningful (.raw (.octet 1)) 9 = false := by decide +kernel
example : hostRep.meaningful (.raw (.half 257)) 9 = true := by decide +kernel
example : (layoutRep Sample).valid (.raw (.octet 42))
    ⟨#[128,7,8,9,42,90,91,92,93,94,95,96,97,98,99,100]⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (reader host).discriminator.read ⟨#[127]⟩ = none := by decide +kernel
example : (reader host).discriminator.read ⟨#[128]⟩ = some 0 := by decide +kernel
example (w : Word) (c : UInt8) (t : UInt64) : ¬ Pun hostRep hostRep (.raw w) (.timed c t) :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (separates host h)

abbrev bare := (wordFrame host).model
example : ValueFamily.Coproduct Word Word.VariantFamily := inferInstance
example : True := by
  fail_if_success have : ValueFamily.GetTag ByteArray Word.VariantFamily := inferInstance
  fail_if_success have : ValueFamily.GetTag (View bare) Word.VariantFamily := inferInstance
  fail_if_success have : ValueFamily.KnownArm (View bare) Word.VariantFamily := inferInstance
  trivial

example : Pun bare bare (.octet 1) (.half 257) :=
  ⟨⟨#[1,1]⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
example : view bare (.octet 1) ≠ view bare (.half 257) := by
  intro h
  have e := congrFun ((view_eq_iff _ _ _).mp h).2 1
  exact Bool.noConfusion (show false = true from e)

-- A valid size and distinct numeric codes alone cannot certify a reader.
def lostCode : Fixed Int8 (layoutOf Int8) :=
  .ofBytes _ (fun _ => ⟨#[0]⟩) (fun _ => rfl)

example : ¬ Nonempty (Discriminator (lostCode.comap Sample.tags.value) Sample.tags.value) := by
  rintro ⟨d⟩
  have e := d.disjoint (x := 0) (y := 1) ⟨⟨#[0]⟩, rfl, rfl⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (Sample.tags.injective e)

-- Correct width, wrong alignment.
example (_packed : Fixed UInt16 (.packed 2)) : Word.arms.Policies Word.payload.defaultLayout := by
  fail_if_success exact Word.byArm (layoutRep UInt8) _packed
  exact words host

-- Same storage, wrong logical tag type.
example : Frame Sample (layoutOf Sample) := by
  fail_if_success exact Sample.unionFrame Target.i386SysV (samples Target.i386SysV) (layoutRep UInt8)
  exact frame Target.i386SysV

-- Preserve complete relative names, including the distinction between
-- nested namespaces and a literal dot in a single identifier.
@[c_union tagged UInt8 (a.b = 1, c.b = 9, «a.b» = 4), c_union_bridge]
private inductive Qualified where
  | a.b (v : UInt8)
  | c.b (v : UInt8)
  | «a.b» (v : UInt8)

def byName : Fin 3 → Nat :=
  Qualified.byArm (on_c.b := 2) («on_a.b» := 3) (on_a.b := 1)

example : [byName 0, byName 1, byName 2] = [1, 2, 3] := rfl

inductive Command where
  | stop
  | send (kind : UInt8) (channel : UInt8) (value : UInt16)

/-- error: c_union_bridge requires a declaration already derived with c_union -/
#guard_msgs in
attribute [c_union_bridge] Command

attribute [c_union] Command
#check_failure Command.arms
attribute [c_union_bridge] Command
example : Command.arms.Fields 0 = Unit := rfl
example : Command.arms.Fields 1 = (UInt8 × UInt8 × UInt16) := rfl
example : Command.arms.put 1 ((3 : UInt8), (4 : UInt8), (5 : UInt16)) = .send 3 4 5 := rfl
example : True := by
  fail_if_success have : HasLayoutRep Command := inferInstance
  fail_if_success have : HasLayoutRepIn host Command := inferInstance
  trivial

@[c_union] inductive Clash where
  | arms (x : UInt8)

/-- error: name 'Silmaril.CUnion.BridgeTests.Clash.arms' already exists -/
#guard_msgs in
attribute [c_union_bridge] Clash

#check_failure Clash.byArm

end Silmaril.CUnion.BridgeTests
