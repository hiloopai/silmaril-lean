module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawDetachFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetachFork.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# `detach-past`, for `fork` (equations.md 4.12; theorems.md (L2))

`detach a; fork[P, Q] c r ≃ fork[P, Q] c (b. detach a; r b)`, at each part with which both are safe.

From left to right the pools have one thread until the left forks: the left detaches `a` and is
ahead by the `detach`; when it forks, the right forks the same child and its parent detaches `a`.

From right to left, when the left forks the right detaches `a` and forks the same child.  Then
the pools have two threads, and more as the child forks, and the right is ahead by the `detach`
of `a` until the parent of the left detaches `a`.  The other threads take the same steps on the two
tables: they have no handle of `a` (`Step.carry_th`).

* `detachK a κ`: the continuation `κ` of a `fork`, with `detach a` before the parent.
* `daf_mid`, `LeSRev.detach_fork`: **what `detach a; fork c r` shows, `fork c (b. detach a; r b)` shows.**
* `AhR`, `ahR_carries`: a pool whose thread `t` is at `detach a`, and the pool in which it has detached
  `a`; the relation is kept as `Step.carry_th` asks.
* `AheadRel`, `ahead_isim`: **a pool that is behind by a `detach`, with any other threads, is simulated
  by the pool ahead.**
* `DFRel`, `dfb_isimRev`, `LeSRev.fork_detach`: **what `fork c (b. detach a; r b)` shows, `detach a; fork c r` shows.**
* `EquivSRev.detach_fork`: **`detach-past`, for `fork`.**
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **What `detach a; fork c r` shows, `fork c (b. detach a; r b)` shows**, at each part with which both
are safe. -/
theorem LeSRev.detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeSRev M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  LeSRev.proof_detach_fork hs hs'

/-- **The relation is kept.**  When the left forks, the right detaches `a` and forks the same
child: the part that the child takes is the same, since the formula is precise and the right is
safe after the `detach`. -/
theorem dfb_isimRev {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeDRev sem Qr Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DFRel (S := S) sem E t a κ p Q) :=
  proof_dfb_isimRev hj hQ hs₀

/-! ## The law -/

/-- **What `fork c (b. detach a; r b)` shows, `detach a; fork c r` shows**, at each part with which both are
safe. -/
theorem LeSRev.fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeSRev M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p :=
  LeSRev.proof_fork_detach hs hs'

/-- **`detach-past`, for `fork`**: `detach a; fork c r ≃ fork c (b. detach a; r b)`, at each part with which both
are safe. -/
theorem EquivSRev.detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivSRev M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  ⟨LeSRev.detach_fork hs hs', LeSRev.fork_detach hs hs'⟩

end Pool

end SSA
