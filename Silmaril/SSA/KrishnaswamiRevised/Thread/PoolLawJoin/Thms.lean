module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawJoin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# `join-join` (equations.md 4.12; theorems.md (L2))

`join a; join b; r ≃ join b; join a; r`, at each part with which both are safe.

The left joins `a` when `a` has stopped; the right waits for `b`.  Until `b` has stopped the left is
ahead by the `join` of `a` (`Thread/PoolLawAhead.lean`): the moves of the environment beside the one
are moves beside the other.  When the left joins `b`, the right joins `b` and then `a`, and the two
pools are the same.

The thread has the handle of `a`, so no other thread joins `a` or detaches it; `a` has stopped, so
no part has its run token, and no move stops it; and its id is known, so no `fork` makes it
again.  The run token is what the pools without it lacked: there an environment could have
the move `gone a`, which saw whether the table had an entry of `a`.

* `JJRel`: the pool of `join a; join b; r` and the pool of `join b; join a; r`, along a run of the first.
* `jj_isim`: the relation is kept.
* `LeSRev.join_join`, `EquivSRev.join_join`: **`join-join`.**
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **What `join a; join b; r` shows, `join b; join a; r` shows**, at each part with which both are
safe. -/
theorem LeSRev.join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeSRev M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  LeSRev.proof_join_join hs hs'

/-- **`join-join`.**  `join a; join b; r ≃ join b; join a; r`, at each part with which both are safe.  The
thread may stop with a part of `Sp`. -/
theorem EquivSRev.join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    EquivSRev M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  ⟨LeSRev.join_join hs hs', LeSRev.join_join hs' hs⟩

end Pool

end SSA
