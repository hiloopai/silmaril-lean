module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.PCode

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Bridge

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls

theorem decode_encode (b : Code Terminal) : decode (encode b) = b :=
  Proofs.decode_encode b

theorem encode_decode (b : Code Next) : encode (decode b) = b :=
  Proofs.encode_decode b

theorem step_encode (l : Codec.Layout) (b : Code Terminal) (s : Machine) :
    step l (expand (encode b)) s = pstep l b s :=
  Proofs.step_encode l b s

theorem execute_encode (l : Codec.Layout) (bs : List (Code Terminal)) :
    execute l (bs.map (expand ∘ encode)) = pexecute l bs :=
  Proofs.execute_encode l bs

theorem execute_decode (l : Codec.Layout) (bs : List (Code Next)) :
    pexecute l (bs.map decode) = execute l (bs.map expand) :=
  Proofs.execute_decode l bs

theorem step_decode (l : Codec.Layout) (b : Code Next) (s : Machine) :
    pstep l (decode b) s = step l (expand b) s := by
  rw [← step_encode, encode_decode]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
