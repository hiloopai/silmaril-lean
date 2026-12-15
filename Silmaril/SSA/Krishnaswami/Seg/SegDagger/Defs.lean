module

public import Silmaril.SSA.Krishnaswami.Seg.SegLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegDagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (G3), iteration: what the runs of a loop show is the iteration of the segments (model 5.8)

* `RC G sc u k`: a head of a round beside `E` (a state of `rsys`) is at the class `k` of the loop.
* `round_of_move`, `move_of_round`, `reach_of_rsys`, `rsys_of_reach`: the rounds of `rsys` are the
  rounds at the classes, with the second mark for the flag.
* `infM_of_rsys`, `rsys_of_infM`: an infinite run of rounds is infinitely many marked rounds at
  the classes.  `body_inf_of_term`, `ainfs_of_reach`: a round with an infinite run.
* `segFam_dagger`: `segFam E G (f† x) p` is the iteration of the families `segFam E G (f x)`.
* `segEl_dagger`: so for the elements of the segments.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- A head of a round beside `E`, with the names known, is at the class `k` of the loop. -/
def RC (G sc : Finset 𝔸) (u : Finset 𝔸 × X × W × E.Q) (k : Res 𝔸 (X × (W × E.FsQ))) : Prop :=
  ∃ (C : Finset 𝔸) (qf : E.FsQ), qf.1 = u.2.2.2 ∧ k = Res.mk C (u.2.1, (u.2.2.1, qf)) ∧
    LRep (E := E) G sc u.1 C u.2.1 (u.2.2.1, qf)

end Machine

end SSA
