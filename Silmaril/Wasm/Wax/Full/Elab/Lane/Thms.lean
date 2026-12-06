module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Elab.Lane.Witness

/-! # Laws of the order witness of `before_hole`

`witnessEvents` (`Elab.Lane.Defs`) is the event walk `beforeHole` scans: `holeEvents`, except
that at a struct literal the holes of its operands come before their emissions. These laws
say that it only reorders emissions:
* `witnessEvents_perm`: it is a permutation of `holeEvents`, for every tree;
* `witnessEvents_holes`: it lists the same holes, in the same order;
* `countHoles_witness`: so it counts the holes as `countHoles` does.

Hole binding (`seqWith` zips `holeEvents`' hole locations with the stack values) and
`countHoles` stay on `holeEvents`; by `witnessEvents_holes` the witness would give the same
binding. Proofs in `Silmaril.Proofs.Wasm.Wax.Full.Elab.Lane.Witness`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Elab

/-- The unfolding of `witnessEvents`, as `holeEvents_eq` for `holeEvents`. -/
theorem witnessEvents_eq (i : Instr Loc) :
    witnessEvents i = match i.desc with
      | .hole => [(true, i.info)]
      | .cast ⟨.hole, l, _⟩ (.ascribed _) => [(true, l)]
      | d =>
        let inner := (holeEvents.children d).flatMap witnessEvents
        holeEvents.prefix d ++
          (if isStructLit d then inner.filter (·.1) ++ inner.filter (!·.1) else inner) ++
          [(false, i.info)] :=
  Proofs.Witness.witnessEvents_eq i

/-- The witness is a permutation of `holeEvents`. -/
theorem witnessEvents_perm (i : Instr Loc) : (witnessEvents i).Perm (holeEvents i) :=
  Proofs.Witness.witnessEvents_perm i

/-- The witness lists the holes of `holeEvents`, in the same order. -/
theorem witnessEvents_holes (i : Instr Loc) :
    (witnessEvents i).filter (·.1) = (holeEvents i).filter (·.1) :=
  Proofs.Witness.witnessEvents_holes i

/-- The witness counts the holes as `countHoles` does. -/
theorem countHoles_witness (i : Instr Loc) :
    ((witnessEvents i).filter (·.1)).length = countHoles i :=
  Proofs.Witness.countHoles_witness i

end Silmaril.Wasm.Wax.Full.Elab
