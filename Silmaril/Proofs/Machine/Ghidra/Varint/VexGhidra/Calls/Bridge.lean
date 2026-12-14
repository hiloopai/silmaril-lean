module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.PCode

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Proofs

theorem decode_encode (b : Code Terminal) : decode (encode b) = b := by
  rcases b with ⟨p,n,ops,t⟩
  cases t <;> rfl

theorem encode_decode (b : Code Next) : encode (decode b) = b := by
  rcases b with ⟨p,n,ops,t⟩
  cases t with
  | boring a => cases a <;> rfl
  | call a _ => cases a <;> rfl
  | ret _ => rfl

theorem step_encode (l : Codec.Layout) (b : Code Terminal) (s : Machine) :
    step l (expand (encode b)) s = pstep l b s := by
  rcases b with ⟨p,n,ops,t⟩
  cases t <;> rfl

private theorem address (b : Code Terminal) : (expand (encode b)).raw.address = b.pc := by
  rcases b with ⟨p,n,ops,t⟩
  cases t <;> rfl

theorem execute_encode (l : Codec.Layout) (bs : List (Code Terminal)) :
    execute l (bs.map (expand ∘ encode)) = pexecute l bs := by
  unfold execute pexecute
  congr 1
  funext pc s
  unfold lookup
  rw [List.filter_map]
  simp only [Function.comp_def, address]
  cases bs.filter (fun b => b.pc == pc) with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | nil => exact step_encode l b s
    | cons _ _ => rfl

theorem execute_decode (l : Codec.Layout) (bs : List (Code Next)) :
    pexecute l (bs.map decode) = execute l (bs.map expand) := by
  rw [← execute_encode, List.map_map]
  simp only [Function.comp_def, encode_decode]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Proofs
