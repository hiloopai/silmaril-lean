module

public import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Defs
meta import Lean.Elab.Tactic.Basic

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

theorem gz_prefix : gz_state.defaultLayout.offset gz_state.field.x = 0 :=
  by decide +kernel

theorem gz_stream (s : gz_state) :
    (gz_state.reflectedFields gz_state.field.strm).get s = s.strm := rfl

theorem ct_data_free : PointerFree ct_data := by decide +kernel

theorem codes_free : PointerFree (Vector code 1444) := by decide +kernel

theorem gz_pointers :
    (PointerMeta.fields gz_state (0 : Fin 1)).direct.map Fin.val = [3, 6, 7, 20] ∧
    (PointerMeta.fields gz_state (0 : Fin 1)).indirect.map Fin.val = [0, 21] :=
  by decide +kernel

theorem deflate_indirect :
    (PointerMeta.fields deflate_state (0 : Fin 1)).indirect.map Fin.val = [40, 41, 42] :=
  by decide +kernel

theorem inflate_direct :
    (PointerMeta.fields inflate_state (0 : Fin 1)).direct.map Fin.val = [0, 10, 16, 22, 23, 30] :=
  by decide +kernel

theorem deflate_metadata : PointerMeta.Full deflate_state ScalarABI.CScalar := by decide +kernel

theorem inflate_metadata : PointerMeta.Full inflate_state ScalarABI.CScalar := by decide +kernel

theorem gz_metadata : PointerMeta.Full gz_state ScalarABI.CScalar := by decide +kernel

variable {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]

open Lean.Elab.Tactic Lean.Meta

@[instance] theorem deflate_metadata_in : PointerMeta.FullIn abi deflate_state ScalarABI.CScalar := by
  run_tac closeMainGoal `decide (← mkDecideProof (← getMainTarget))

@[instance] theorem inflate_metadata_in : PointerMeta.FullIn abi inflate_state ScalarABI.CScalar := by
  run_tac closeMainGoal `decide (← mkDecideProof (← getMainTarget))

@[instance] theorem gz_metadata_in : PointerMeta.FullIn abi gz_state ScalarABI.CScalar := by
  run_tac closeMainGoal `decide (← mkDecideProof (← getMainTarget))

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
