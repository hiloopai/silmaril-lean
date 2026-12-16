module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# Resource ownership through the worker protocol

The worker retains its private credential, apart from the half temporarily
deposited with a certificate. Unmentioned resources, including attachments
from overwritten messages, remain with the worker.

The parts and separating joins are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open SepAlg
open scoped ProdAlg

/-- The channel share separates from the private credential and any accumulated resources. -/
def Worker.base (w : Worker) (i j : ℕ) (held : Bool) (p : PartR) : Prop :=
  ∃ q, Sub (sealPart w.id w.credit j) q ∧ Join q (handling wire i held) p

/-- While preparing a message the worker also owns the register. -/
def Worker.preparing (w : Worker) (i j : ℕ) (p : PartR) : Prop :=
  ∃ (m : Msg) (q : PartR), w.base i j true q ∧ Join q ((some ⟨m⟩, emp) : PartR) p

/-- The prescribed resources of a worker whose channel share is `1 / 2 ^ i`.
At a read or release the register and attachment describe the same message.
At a write the outgoing attachment is available separately. -/
def Owned (w : Worker) (i : ℕ) : Phase → PartR → Prop
  | .take _, p => w.base i 0 false p
  | .look _, p => ∃ m q, w.base i 0 true q ∧ Join q (payload m) p
  | .make a n _, p => permits w.credit a n ∧ w.preparing i 0 p
  | .collect a n _ ℓ, p =>
      ∃ q, w.preparing i 1 q ∧ Join q (cell World ℓ (LCell.full false (.sign w.id a n))) p
  | .write m _, p => ∃ q, w.preparing i 0 q ∧ Join q (attachment m) p
  | .give m _, p => ∃ q, w.base i 0 true q ∧ Join q (payload m) p
  | .blocked, p => Sub (sealPart w.id w.credit 0) p

end SSA.LocalDivergence.Relay
