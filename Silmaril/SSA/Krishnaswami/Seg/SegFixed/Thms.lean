module

public import Silmaril.SSA.Krishnaswami.Seg.SegBind.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegFixed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegFixed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the runs of a tree show is unchanged by waiting on each side (model 5.8, (start) and (end))

`segEl c` is fixed by the waiting element of the segments: the environment may move, while its
frames fit the part, before the first step of the thread and after its exit.  This follows from
the unit and the sequencing: `c = ret () ; c` and `c = c ; ret`.

* `segEl_fixed`: `wait ; segEl c = segEl c` and `segEl c ; wait = segEl c`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- What the runs of a tree show is unchanged by waiting on each side. -/
theorem segEl_fixed (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) :
    (Seg.nseg 𝔸 (E.nenv hN).div).Fixed (Seg.waitS (E.nenv hN)) (segEl hE hI hW hN c) :=
  proof_segEl_fixed hE hI hW hN c

end Machine

end SSA
