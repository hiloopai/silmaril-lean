module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Independent

/-! Equality includes errors, memory events and the continuation validator. -/

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent

theorem step_eq (l : Codec.Layout) (b : Code Terminal) (s : Machine) :
    step l b s = pstep l b s :=
  Proofs.step_eq l b s

theorem execute_eq (l : Codec.Layout) (bs : List (Code Terminal)) :
    execute l bs = pexecute l bs := by
  unfold execute pexecute
  simp only [step_eq]

theorem step_encoded (l : Codec.Layout) (p : Code Terminal) (s : Machine) :
    step l p s = Calls.step l (expand (encode p)) s := by
  rw [step_eq, step_encode]

theorem execute_encoded (l : Codec.Layout) (ps : List (Code Terminal)) :
    execute l ps = Calls.execute l (ps.map (expand ∘ encode)) := by
  rw [execute_eq, execute_encode]

theorem step_decoded (l : Codec.Layout) (b : Block) (p : Code Terminal)
    (h : decodeRaw b = some p) (s : Machine) :
    step l p s = Calls.step l b s := by
  rw [step_eq, step_raw l b p h]

theorem execute_decoded (l : Codec.Layout) (bs : List Block) (ps : List (Code Terminal))
    (h : bs.mapM decodeRaw = some ps) :
    execute l ps = Calls.execute l bs := by
  rw [execute_eq, execute_raw l bs ps h]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
