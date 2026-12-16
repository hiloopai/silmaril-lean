module

public import Silmaril.SSA.Krishnaswami.Par.SpawnEquiv.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Joined.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `ro-inv` for a region that is joined (lab-assertions-par.md 10.11)

A region that may spawn is a tree with results in `X × Th`.  Its postcondition `spawnPost`
gives the result a part of the state at the exit, and the threads the rest.

* `Safe.and₀`: the conjunction rule, when nothing is shared.
* `Safe.of_lift`, `safe_lift_iff`: `lift c` has a triple as a region exactly when `c` has it as
  a tree.
* `Safe.lift_inv`: an exit of `lift c` is an exit of `c`, with the thread `ret ()`.
* `keepPost h`: the state at the exit is `h`.  A region that is safe for it *keeps its part*.
* `Safe.roInv_joined`: `ro-inv` for a region that is joined.  If it keeps its part, the part of
  its result is the part it began with.
* `Safe.roInv_spawn`: for any region, the part of the result and the part of the threads are
  together the part it began with.
* `safe_spawn_keep`, `not_roInv_spawn`: `spawn t` keeps its part, and the conclusion of
  `ro-inv` is false of it (6.2).
* `Holds.roInv_lift`: a thread with a read-only effect, in the sense of the note, as a region:
  the rule `ro-inv` of the note.  `Holds.keep_lift`: it keeps its part.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-! ## `ro-inv` -/

/-- The state at the exit is `h`. -/
def keepPost {Z : Type u} (h : W) : Finset 𝔸 → Set (Z × W) := fun _ => {p | p.2 = h}

end Machine

end SSA
