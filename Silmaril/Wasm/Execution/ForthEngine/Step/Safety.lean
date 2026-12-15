module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs

/-! # Safety conditions for the resident Forth command emitter -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

/-- The allocated memory contains all live slots. The PC can be out of
bounds, since the engine checks it before fetching. -/
structure Live (im : Image) (pages : Nat) : Prop where
  code : (im (.hdr .len)).toNat < pages * 4096
  data : (im (.hdr .sp)).toNat < pages * 4096
  returns : (im (.hdr .rp)).toNat < pages * 4096

def WritesSafe (im : Image) (args : List Cell) (pages : Nat) (writes : List Write) : Prop :=
  ∀ w ∈ writes, w.1.safe im args pages ∧ w.2.safe im args pages

/-- Require safety only on the selected path. A commit with a space request
evaluates its writes only after a grant. External code has a separate contract. -/
def Cmd.safe (im : Image) (args : List Cell) (pages : Nat) : Cmd → Prop
  | .done _ | .external => True
  | .test op x y yes no =>
    x.safe im args pages ∧ y.safe im args pages ∧
      if op.test (x.eval im args) (y.eval im args) then yes.safe im args pages
      else no.safe im args pages
  | .commit none ws => WritesSafe im args pages ws
  | .commit (some i) ws => i.safe im args pages ∧ i.eval im args < maxSlots ∧
      WritesSafe im args (max pages (Room.required (i.eval im args))) ws

end Silmaril.Wasm.Execution.ForthEngine.Step
