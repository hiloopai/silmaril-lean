module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Elab.Lane.Witness
import Silmaril.Proofs.Wasm.Wax.Full.ElabSeqWithStep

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

The position `before_hole` reports (`beforeHolePos`) only moves the diagnostic:
* `beforeHole_eq_first`: the verdict is the witness's first emission before a hole;
* `beforeHole_failure`: once `beforeHole` has rejected a statement, `seqWith`'s failing action
  fails, with the same message, at `beforeHolePos`, reading the environment and the state
  and changing neither;
* `beforeHolePos_fallback`: when the declared order is unknown, the location is the witness's.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Elab

/-- One `seqWith` iteration after a prepared plain frame and successful recursion. -/
theorem seqWithStep_plain
    (recur : Instr Loc → ElabM TypedInstr)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (n k : Nat) (j : Instr Loc) (out : Array TypedInstr) (stack : Array Cell) (poly : Bool)
    (env : ModuleEnv) (σ σ' : State) (j' : TypedInstr)
    (hcount : countHoles j = 0)
    (hargs : statementArgs stack.size j.desc = 0)
    (hprepared : σ.holes = [] ∧ σ.blockArgs = #[])
    (htrail : trailing = none)
    (hrec : recur j env {σ with reachable := !poly} = .ok (j', σ'))
    (hclear : σ'.holes = [] ∧ σ'.blockArgs = #[]) :
    seqWithStep recur trailing n k j out stack poly env σ =
      .ok ((out.push j', (stackAfter j.desc j'.info.cells σ'.reachable stack poly).1,
        (stackAfter j.desc j'.info.cells σ'.reachable stack poly).2), σ') :=
  Proofs.seqWithStep_plain recur trailing n k j out stack poly env σ σ' j' hcount hargs
    hprepared htrail hrec hclear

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

/-- `beforeHole` is the first emission before a hole in the witness. -/
theorem beforeHole_eq_first (i : Instr Loc) : beforeHole i = firstBeforeHole (witnessEvents i) :=
  rfl

/-- The failure `seqWith` raises for `beforeHole i = some l`: the `before_hole` message at
`beforeHolePos` in the state at the rejection. `beforeHolePos` is a total, pure function of
the module environment and that state, so the action can neither succeed, nor fail otherwise,
nor change the state. -/
theorem beforeHole_failure {α : Type} (i : Instr Loc) (l : Loc) (m : String) (env : ModuleEnv)
    (σ : State) :
    (do fail (beforeHolePos (← read) (← get) i l) m : ElabM α) env σ =
      .error ⟨beforeHolePos env σ i l, m⟩ := rfl

/-- The stateless model is the general one resolving no descriptor allocation. -/
theorem declaredOrderEvents_eq (T : GC.TypeTable) (resolve : ValType → Option ValType)
    (e : Option Ident) (i : Instr Loc) :
    declaredOrderEvents T resolve e i = declaredOrderEventsWith (fun _ => none) T resolve e i :=
  rfl

/-- Where a literal of the statement does not resolve by syntax, the position is the witness's. -/
theorem beforeHolePos_fallback (env : ModuleEnv) (σ : State) (i : Instr Loc) (l : Loc)
    (h : declaredOrderEventsWith (localDescTarget? env.typeTable σ) env.typeTable
      (resolvedValType? env) none i = none) :
    beforeHolePos env σ i l = l := by
  simp [beforeHolePos, h]

end Silmaril.Wasm.Wax.Full.Elab
