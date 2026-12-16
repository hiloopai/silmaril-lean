module

public import Silmaril.SSA.Krishnaswami.Par.Defs.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Local.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Threads that own a part of the state (lab-assertions-par.md §3, §6)

Two invariants of a thread and the part `h` of the state it owns.  Both say that a step
from `h · g` leaves the frame `g` alone and that the thread does not fault.

* `LocalInv`: moreover a step from `h · g` is a step from `h · g₂`, for every frame `g₂` that the
  names of the step avoid.  This is the thread of the note that is *safe*: it does not
  inhale.
* `PersInv`: a step from `h · g` to `h' · g` is a step from `h · g₂` whenever `h' · g₂` is defined.  An
  `inhale` has this: the heap it adds fits wherever the result is defined.

`PExits.seq`: let the first thread have `PersInv` and the second `LocalInv`, on separate
parts.  Then every run of the pool that exits has the names, the results and the last
state of a run in which the second thread runs to its end and then the first does.
With `PExits.of_seq` this says that the exits of the pool are those of "the local thread
first".
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The invariant of a thread that may inhale. -/
structure PersInv (J : Tree S.R X → W → Prop) : Prop where
  /-- a step leaves the frame alone -/
  frame : ∀ {c h g w B c' w'}, J c h → Join h g w → M.Step c w B c' w' →
    ∃ h', Join h' g w' ∧ J c' h'
  /-- a step can be taken in another frame, if its result is defined there -/
  move : ∀ {c h g w B c' w' h' g₂ w₂ w₂'}, J c h → Join h g w → M.Step c w B c' w' →
    Join h' g w' → Join h g₂ w₂ → Join h' g₂ w₂' → Disjoint B (supp g₂) → M.Step c w₂ B c' w₂'
  /-- no step faults -/
  safe : ∀ {c h g w a κ}, J c h → Join h g w → c = Tree.node a κ → M.step a w ≠ none

/-- The invariant of a thread that is local. -/
structure LocalInv (L : Tree S.R X → W → Prop) : Prop where
  /-- a step leaves the frame alone -/
  frame : ∀ {c h g w B c' w'}, L c h → Join h g w → M.Step c w B c' w' →
    ∃ h', Join h' g w' ∧ L c' h'
  /-- a step can be taken in any other frame that its names avoid -/
  move : ∀ {c h g w B c' w' h' g₂ w₂}, L c h → Join h g w → M.Step c w B c' w' →
    Join h' g w' → Join h g₂ w₂ → Disjoint B (supp g₂) →
    ∃ w₂', Join h' g₂ w₂' ∧ M.Step c w₂ B c' w₂'
  /-- no step faults -/
  safe : ∀ {c h g w a κ}, L c h → Join h g w → c = Tree.node a κ → M.step a w ≠ none

end Machine

end SSA
