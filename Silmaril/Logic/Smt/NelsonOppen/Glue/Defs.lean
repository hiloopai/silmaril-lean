module

public import Silmaril.Logic.Smt.NelsonOppen.Signature
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-! # Transport and gluing of first-order structures -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

/-- Move a first-order structure onto an equivalent family of carriers. Operations are
conjugated by the sortwise equivalences and relations are pulled back along their inverses. -/
def transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) : FOL.Structure Sg where
  carrier := C
  op {_ w s} o args := e s (M.op o (fun j => (e (w j)).symm (args j)))
  rel {_ w} r args := M.rel r (fun j => (e (w j)).symm (args j))

/-- Interpret the tagged symbols on the left carriers, moving the right interpretation onto
those carriers along `e`. Both languages keep the same sorts and share logical equality. -/
def glue {S : Type} {L R : Language S} (M : FOL.Structure L.toFOL)
    (N : FOL.Structure R.toFOL) (e : ∀ s, N.carrier s ≃ M.carrier s) :
    FOL.Structure (L.sum R).toFOL where
  carrier := M.carrier
  op o args := match o with
    | .inl o => M.op o args
    | .inr o => (transport N e).op o args
  rel r args := match r with
    | .inl r => M.rel r args
    | .inr r => (transport N e).rel r args

end Silmaril.Logic.Smt.NelsonOppen
