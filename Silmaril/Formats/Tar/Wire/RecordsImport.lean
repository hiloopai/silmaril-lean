module

import Silmaril.Formats.Tar.Wire.Records

open Silmaril Silmaril.CReflect Silmaril.ScalarABI Silmaril.Formats.Tar.Wire

#synth HasPointerInfo Block
#synth PointerFree Block
#synth PointerMeta.Full Block CScalar
#synth PointerMeta.FullIn Target.win64 Block CScalar

example : PointerFree Block ∧ PointerMeta.Full Block CScalar :=
  ⟨inferInstance, inferInstance⟩
example : pointerInfo Block = .free := PointerFree.free Block
example : PointerFree (Vector Block 2) := inferInstance

example : CTypeLike Ustar CScalar := inferInstance
example : PointerMeta.Full V7 CScalar := inferInstance
example : PointerMeta.Full Sparse CScalar := inferInstance
example : PointerMeta.Full Ustar CScalar := inferInstance
example : PointerMeta.Full OldGNU CScalar := inferInstance
example : PointerMeta.Full SparseHeader CScalar := inferInstance
example : PointerMeta.Full Star CScalar := inferInstance
example : PointerMeta.Full StarIn CScalar := inferInstance

section

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

example : PointerMeta.FullIn abi V7 CScalar := inferInstance
example : PointerMeta.FullIn abi Sparse CScalar := inferInstance
example : PointerMeta.FullIn abi Ustar CScalar := inferInstance
example : PointerMeta.FullIn abi OldGNU CScalar := inferInstance
example : PointerMeta.FullIn abi SparseHeader CScalar := inferInstance
example : PointerMeta.FullIn abi Star CScalar := inferInstance
example : PointerMeta.FullIn abi StarIn CScalar := inferInstance
example : CTypeLikeIn abi Block CScalar := inferInstance
example : PointerMeta.FullIn abi Block CScalar := inferInstance

end

namespace IndependentBuffer

private abbrev abi := Target.x86_64SysV
private abbrev wire := bindingIn abi Block
private abbrev arms : ArmProviders (.explicit abi) CScalar (shapeOf Block) :=
  CTypeLikeIn.providers (abi := abi) (T := Block)

example : PointerMeta.tagType? wire = none := rfl
example : PointerMeta.policyOf wire arms = .payloads ∧ PointerMeta.treePolicy wire arms = .payloads :=
  ⟨rfl, rfl⟩
example (v : Fin 7) : PointerMeta.armProvider wire arms v = none := rfl
example (v : Fin 7) : PointerMeta.nominal? Block v = none := rfl

private abbrev buffer : ArmProviders (.explicit abi) CScalar (shapeOf Block) :=
  { arms with variant := Fin.cases (some (Provider.explicit abi (T := RawBlock))) (fun _ => none) }

private theorem buffer_agrees : wire.agrees Block buffer := by
  refine ⟨(CTypeLikeIn.agrees (abi := abi) (T := Block)).1, ?_⟩
  exact Fin.cases rfl fun i => (CTypeLikeIn.agrees (abi := abi) (T := Block)).2 i.succ

local instance : CTypeLikeIn abi Block CScalar := ⟨buffer, buffer_agrees⟩

example : ¬ PointerMeta.FullIn abi Block CScalar := by decide +kernel

section Unknown

local instance : PointerMeta.ArmInfo Block :=
  ⟨Fin.cases (some ⟨.unknown⟩) (fun _ => none)⟩

example : ¬ PointerMeta.FullIn abi Block CScalar := by decide +kernel
example : pointerInfo (Vector Block 1) = .unknown := rfl
example : ¬ PointerFree (Vector Block 1) := by decide +kernel
example : PointerFree (Vector Block 0) := inferInstance

end Unknown

local instance : PointerMeta.ArmInfo Block :=
  ⟨Fin.cases (some (inferInstanceAs (HasPointerInfo RawBlock))) (fun _ => none)⟩

example : PointerMeta.FullIn abi Block CScalar := inferInstance

end IndependentBuffer
