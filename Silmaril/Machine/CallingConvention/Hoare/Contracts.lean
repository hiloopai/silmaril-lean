module

public import Silmaril.Machine.Abi.Thms
public import Silmaril.Logic.Hoare.Function.Contracts

/-! # Using existing procedure ABI descriptors as function representations -/

@[expose] public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Institution.Bridges.Contracts (Contract Model Sat)
open Silmaril.Logic.Hoare.Function (Representation)

variable {V : Abi.Vocab} {S D : Type} (C : Abi.Convention V S D) (p : V.Proto)

/-- Preserve the established convention's observation of a malformed
return as `none`. Clients can reject this case in the postcondition. -/
def ofAbi : Representation (V.Args p) (Option (V.Ret p)) S S where
  entry := C.Entry p
  decode _ := C.Observe p

/-- A boundary that rejects malformed returns regardless of the postcondition. -/
def strictAbi : Representation (V.Args p) (V.Ret p) S S where
  entry := C.Entry p
  decode _ s t r := C.Return p s t ∧ C.ResultAt p s t r

theorem ofAbi_encodable (a : V.Args p) : (ofAbi C p).encodable a := C.inhabited p a

def lowerContract (c : Contract (V.Args p) (Option (V.Ret p))) : Contract S S :=
  ⟨(ofAbi C p).lowerPre c.pre, (ofAbi C p).lowerPost c.pre c.post⟩

theorem lowerContract_eq (c : Contract (V.Args p) (Option (V.Ret p))) :
    lowerContract C p c = C.translate p c :=
  Contract.ext rfl (funext fun s => funext fun t => propext
    ⟨fun h a e yes => (h a e yes).2, fun h a e yes => ⟨C.observe_total p s t, h a e yes⟩⟩)

/-- The established contract institution tests relational outcome
existence. All-path progress remains a separate obligation. -/
theorem sat_lowerContract (m : Model S S) (c : Contract (V.Args p) (Option (V.Ret p))) :
    Sat m (lowerContract C p c) ↔ Sat (C.reduce p m) c := by
  rw [lowerContract_eq, C.sat_translate]

end Silmaril.Machine.CallingConvention.Hoare
