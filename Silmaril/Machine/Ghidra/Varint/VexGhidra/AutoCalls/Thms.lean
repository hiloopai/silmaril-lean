module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Reverse
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Program
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Allocation

/-! The flat compiler needs no admission test, fuel adjustment or semantic certificate. -/

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls

theorem step_correct (l : Codec.Layout) (b : Calls.Block) (s : Calls.Machine) :
    step l (compile b) s = Calls.step l b s :=
  Proofs.block l b s (Proofs.backend l b s)

theorem execute_correct (l : Codec.Layout) (bs : List Calls.Block) :
    execute l (toPCode bs) = Calls.execute l bs :=
  Proofs.program l bs (step_correct l)

theorem normalized_correct (l : Codec.Layout) (ps : List (Calls.Code Calls.Terminal)) :
    execute l (toPCode (toVex ps)) = Calls.Independent.execute l ps := by
  rw [execute_correct,reverse_correct]

theorem same_image (l : Codec.Layout) (a b : List Calls.Block) (h : toPCode a = toPCode b) :
    Calls.execute l a = Calls.execute l b := by
  rw [← execute_correct, h, execute_correct]

theorem forward_append (a b : List Calls.Block) :
    toPCode (a ++ b) = toPCode a ++ toPCode b := List.map_append

theorem reverse_append (a b : List (Calls.Code Calls.Terminal)) :
    toVex (a ++ b) = toVex a ++ toVex b := List.map_append

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
