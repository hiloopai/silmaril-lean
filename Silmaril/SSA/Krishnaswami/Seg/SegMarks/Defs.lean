module

public import Silmaril.SSA.Krishnaswami.Seg.SegRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegMarks.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs beside an environment with the two marks (model 5.8, "Segments with names")

What `SSA/Seg/SegRuns.lean` left open, on the way to "`segFam` is in the carrier".

* `AExits.of_marks`, `AExits.to_marks`, `AExits.marks_shift`: a run beside `E.marks` is a run beside
  `E`; a run beside `E` is one beside `E.marks` from any mark; and the mark at the end is the mark
  at the start times the mark of the run, which does not depend on the mark at the start.  A run
  whose mark has no move made no name and is at the state where it began.
* `AExits.still_marks`, `AExits.marks_still`: the runs beside `E` standing still are the runs
  beside `E.marks` whose mark has no move.
* `ARuns.state_supports`: the state after a run has the names of the first state and those the
  moves made.
* `segFam_ex_of`, `segFam_ex_run`: the two halves of `segFam_ex_iff`, with the state at the end
  as a state with a finite support.
* `segFam_dead_iff`, `segFam_inf_iff`: the dead ends and "infinite" do not depend on the names
  known from which the runs are taken.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

section Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- A state with a finite support. -/
def _root_.SSA.Env.FsQ.of (q : E.Q) {t : Finset 𝔸} (h : Supports (↑t : Set 𝔸) q) : E.FsQ :=
  ⟨q, t, h⟩

end Named

end Machine

end SSA
