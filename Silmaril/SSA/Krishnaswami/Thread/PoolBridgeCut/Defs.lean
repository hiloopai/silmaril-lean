module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Trees with the same first segment are the same as pools
(notes/concurrent/proofs-pools.md (P7), "A segment"; (P9) (a))

The pool of one thread `t` beside an environment `E` runs the first segment of the tree of `t` until
`t` comes to an end of it: a result or a thread node.  What the pool shows until then is what the
first segment shows beside `E.seg` (`PoolBridge.lean`).  If the first segment of another tree shows
the same there, with the same ends, the pool of the other tree comes to the same state at the end,
renamed, and from there the two pools are one.

* `Cfg.AtEnd σ t`: the thread `t` is at an end of its first segment.
* `reach_seg`, `div_seg`, `inf_seg`: a run of a pool of one thread stays in the first segment, or
  comes to an end of it and goes on from there.
* `seg_exits`, `seg_covers`, `seg_divAt`, `seg_infs`: what the pool shows in the first segment, the
  first segment shows beside `E.seg`.  `exits_seg`, `covers_seg`, `divAt_seg`, `infs_seg`: what the
  first segment shows beside `E.seg`, the pool shows.  These say nothing of a second tree: they are
  for any relation between the ends of two segments.
* `catch_reach`, `catch_div`, `catch_inf`: a pool that has come to a state of another run, renamed,
  shows what the other run shows from there.
* `shows_in_seg`: while `t` stays in its first segment, the pool of `c'` shows what the pool of `c`
  shows, if the first segment of `c'` shows beside `E.seg` what that of `c` shows without an exit.
* `end_rel`: **the first segment of (P7), for any relation on ends**: if each exit of the first
  segment of `c` beside `E.seg` has an exit of that of `c'` with a related end, then where the pool of
  `c` has `t` at an end of its first segment, the pool of `c'` comes, renamed, to the same pool with `t`
  at a related end.
* `shows_of_cut`: **if the first segment of `c'` shows beside `E.seg` what that of `c` shows, with the
  same ends, the pool of `c'` shows what the pool of `c` shows.**
* `ShowsLeS.of_cut`, `LeS.of_cut`: so refinement along frames of the first segments gives `≤`.
* `Equiv.of_agreeNom`: **the bridge, (P9) (a)**: two trees of the model that agree along frames at the
  state of a part are equal as pools there.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## The end of the first segment -/

/-- The thread `t` is at an end of its first segment: at a result or at a thread node. -/
def Cfg.AtEnd (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Prop :=
  ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (e : Tree.End 𝔸 Fml S X),
    σ.pool.val t = some (c, p) ∧ Tree.cut c = Tree.ret e

end Pool

end SSA
