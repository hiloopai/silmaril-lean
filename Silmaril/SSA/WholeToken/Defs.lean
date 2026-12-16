module

public import Silmaril.SSA.CASDiscard.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase.Thms

/-!
# Whole atomic tokens and message visibility

Neel Krishnaswami, *ssa-v2*, concurrent `ra/cas.md` §6 and `hiding.md` §3.
See `NOTICES/KrishnaswamiSSA`. A split of one state carries no proof of
how its holdings acquired their views.
-/

@[expose] public section

namespace SSA.WholeToken
open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The protocol deposits exactly the empty part at every value. -/
def emptyProtocol : RSem A (CMem A Unit) Unit := fun _ _ => {emp}

/-- The owner holds the whole cell. The world holds its history. -/
noncomputable def owner (l : A) (h : Hist A) : APart A Unit Unit :=
  acell Unit l (ACell.full () h.firstTs)

/-- The full token and the one-location physical history. -/
noncomputable def whole (l : A) (h : Hist A) : APart A Unit Unit :=
  ((FMap.single l ⟨h⟩, (owner l h).1.2), emp)

/-- A current holding and a compatible invariant reserve, without a reachability premise. -/
structure Snapshot (l : A) (h : Hist A) (V : RA.View A) : Prop where
  token : owner l h ∈ atTok Unit 1 l () V
  current : CurC V (owner l h).1
  split : Join (owner l h) (hpt Unit Unit l h) (whole l h)
  invariant : AtInv emptyProtocol (fun _ _ => ()) (hpt Unit Unit l h) (whole l h).1

end SSA.WholeToken
