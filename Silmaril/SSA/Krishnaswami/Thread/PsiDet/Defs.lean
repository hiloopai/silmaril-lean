module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Run.BehaveIter.Thms
public import Silmaril.SSA.Krishnaswami.Par.Along.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiDet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `Ψ_det` has the laws of a predicate on segments (notes/concurrent/model.md 5.12)

`psiDet M Z D c h`: from `h` in every frame, `out(c, ·)` has one element.  It has the laws `SegLaws`
that `π`-safety asks of a predicate on segments.

The laws of `SegLaws` for `;` and for loops give the predicate at the ends `SegEnd` of a segment,
where the frame may change at each step.  The rules for `Ψ_det` (`OneOut.bind`, `Det.dagger`) ask it
at the exits of the runs in one frame.  Two bridges, for any predicate, are stated apart:

* `SegEnd.smul`: the ends of a segment are carried by permutations.
* `Exits.segEnd_perm`: an exit of a run in one frame is an end, up to a permutation that fixes any
  finite set that the names of the run avoid.
* `Exits.of_segEnd`: so a predicate that holds at the ends, and is carried by the permutations that
  fix the names known and those of the frame, holds at the exits of the runs in that frame.
* `loopInv I D₀`: the closure of an invariant of a loop, which is a predicate with the names known,
  under the permutations that fix `D₀`.  It is a set with the support `D₀` (`loopInv_supports`), each
  round has the predicate from it and its ends that return to the loop are in it (`loopInv_round`),
  and each round is a triple from it to `⊤ + loopInv I D₀` (`loopInv_triple`).

Then:

* `OneOut.smul`, `psiDet_smul`: `Ψ_det` is equivariant.
* `psiDet_safe`, `psiDet_ret`, `psiDet_frame`, `psiDet_bind`, `psiDet_dagger`: the laws.
* `segLaws_det`: `Ψ_det` has `SegLaws`.
* `AExits.exits_alone`, `psiDet_along`, `psiDet_along_unique`: with `Ψ_det`, every exit of a run
  beside an environment is the one outcome of the tree from its part alone.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

/-! ## From the ends of a segment to the exits of the runs in one frame

For any predicate.  Nothing here is about `Ψ_det`. -/

section Bridge

/-- The closure of an invariant of a loop under the permutations that fix `D₀`: the states of the
loop and parts that a permutation that fixes `D₀` takes to ones in the invariant, with names known
that have `D₀`. -/
def loopInv (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) : Set (X × W) :=
  {p | ∃ (π : FinPerm 𝔸) (D : Finset 𝔸) (x : X) (h : W), (∀ a ∈ D₀, π a = a) ∧ D₀ ⊆ D ∧
    I D x h ∧ p = (π • x, π • h)}

end Bridge

/-- `Ψ_det`: one outcome from the part in every frame. -/
def psiDet (M : Machine 𝔸 S W) : M.SegPred := fun _Z _ _D c h => M.Det c {h}

end Machine

end SSA
