module

public import Silmaril.SSA.Krishnaswami.Seg.Wait.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Wait.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Wait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a s l u

namespace SSA.Seg

open Nom

variable {S : Type s} {L : Type l}

variable {mv : S → Bool → S → Prop}

variable {U : Type u}

/-- What the unit of the segments shows from a position: the ends `x` at each position that the
moves reach; it covers the states passed, diverges nowhere, and is infinite if the moves are. -/
theorem segPlain_ret_run (𝔸 : Type a) [DecidableEq 𝔸] [Nominal 𝔸 U] (st : S → L)
    (mv : S → Bool → S → Prop) (u : U) {X : Type u} [Nominal 𝔸 X] (x : X) (p : S) :
    ((segPlain 𝔸 st mv u).ret x).1.run p =
      { ex := {e | Moves mv e.1 p e.2.2 ∧ e.2.1 = x}
        dead := {d | ∃ m p', Moves mv m p p' ∧ d = Dead.covers (st p')}
        inf := MInf mv p } :=
  proof_segPlain_ret_run 𝔸 st mv u x p

end SSA.Seg
