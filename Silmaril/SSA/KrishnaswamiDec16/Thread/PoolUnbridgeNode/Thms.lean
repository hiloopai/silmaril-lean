module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeNode.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The converse of the bridge fails for trees with thread nodes
(notes/concurrent/theorems.md (P9), (P7), (T4); equations.md 4.12)

For two thread trees with no thread node, equal pools at a part with no tokens give agreement
along frames (`Pool.Equiv.agreeNom`, `Thread/PoolUnbridgeOrder.lean`).  For thread trees with nodes the
form that would be the converse of `Pool.EquivS.of_cut` is false: equal pools do not give agreement
of the first segments along frames, with the same ends or with related ends (`EndRel`).  The
counterexample is a law of threads, `newlock-destroy` ([equations 4.12]):

  `let ℓ = newlock[R]; destroy ℓ; ret x  ≃  ret x`

holds of pools (`Pool.EquivS.newlock_destroy`), and the first segment of the left side ends at the
node `newlock[R]`, that of the right side at the exit `x`.  A first segment along frames shows its
end; an environment of pools sees of a thread node only what it does to the table and to the
tokens, and `newlock` followed by `destroy` of the same lock does nothing that it sees.

* `Machine.not_relHalf_cut_thr_ret`: the first segment of a thread node is not related to that of
  `ret x`, by a relation on ends that relates no thread node to an exit.
* `EndRel.not_inr_inl`: `EndRel` is such a relation.
* `Pool.EquivS.not_cut`: **the counterexample.**  The two sides of `newlock-destroy` are equal as
  pools; their first segments are not in agreement along frames with ends related by `EndRel`,
  for any relation on the continuations, nor in `≈_∥`; and they are not in `≈_T`.
* `Pool.safeD_newlock_destroy_ret`: the left side is safe with a part that has a part of the precise
  formula `R`; `ret x` is safe (`safeD_ret`).  The hypotheses of the counterexample hold.
* `Machine.not_piSafe_thr`: a thread node whose generator does not have `π` is not `π`-safe.
* `Pool.EquivS.not_piSafe`: **equal pools do not have the same predicates of effects at `ro` and at
  `det`**: where `ret x` is `π`-safe, for `π` one of `ro` and `det`, the left side of
  `newlock-destroy` is equal to it as a pool and is not `π`-safe.
* `Pool.EquivS.not_piSafe_acquire`: **nor at `nb`**: the left side of `acquire-release₁`,
  `acquire ℓ; release ℓ; r`, is equal as a pool to `r` at a part with the whole cell of `ℓ`, not held
  (`Pool.EquivS.acquire_release`), and it is `π`-safe for no `π`: the generator of `acquire` has no
  predicate.  `Pool.safeD_acquire_release_ret`: it is safe at `ret x`, where the formula is precise.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- `EndRel` relates no thread node to an exit. -/
theorem EndRel.not_inr_inl {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸} {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {x : X}
    {p : Part 𝔸 W Fml} : ¬ EndRel sem R Q Sp G (Sum.inr t) (Sum.inl x) p :=
  EndRel.proof_not_inr_inl

namespace Machine

/-- The first segment of a thread node is not related to that of `ret x`, by a relation on ends
that relates no thread node to an exit: beside the environment that does nothing, the first ends
at the node and the second at `x`. -/
theorem not_relHalf_cut_thr_ret
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop}
    (hρ : ∀ G t x h', ¬ ρ G (Sum.inr t) (Sum.inl x) h') (k : ThrKind.{u})
    (v : ThrKind.ArgF 𝔸 Fml k) (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) (x : X)
    (D : Finset 𝔸) (h : W) :
    ¬ M.RelHalf ρ D (Tree.cut (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
      (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) h :=
  proof_not_relHalf_cut_thr_ret hρ k v κ x D h

variable {Ψ : M.SegPred} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- A thread node whose generator does not have `π` is not `π`-safe. -/
theorem not_piSafe_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hg : ∀ p, ¬ gen (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) :
    ¬ M.PiSafeRev sem Ψ gen Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_not_piSafe_thr hg

end Machine

namespace Pool

open Machine

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {R : Fml}
  {x : X}

/-- **The converse of the bridge fails for trees with thread nodes.**  The two sides of
`newlock-destroy`, at `ret x`, are equal as pools at each part with which both are safe.  Their first
segments are not in agreement along frames with ends related by `EndRel`, whatever the relation
on the continuations; they are not in `≈_∥`; and the two trees are not in `≈_T`. -/
theorem EquivSRev.not_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p) :
    EquivSRev M sem Sp D (newlockN R fun ℓ => destroyN ℓ (Tree.ret x)) (Tree.ret x) p ∧
      (∀ (R' : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)),
        ¬ M.RelNom (fun G e e' h' => EndRel sem R' Q Sp G e e' (h', p.2)) D
          (Tree.cut (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))
          (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p.1) ∧
      ¬ M.AgreeNom D
          (Tree.cut (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))
          (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p.1 ∧
      ∀ Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml), ¬ M.TEqRev sem Q Sp D
        (newlockN R fun ℓ => destroyN ℓ (Tree.ret x)) (Tree.ret x) p :=
  EquivSRev.proof_not_cut hW hE hI hsem hp hs hs'

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two nodes of one kind with equal arguments and equal continuations. -/
theorem node_congr {S' : ActSig.{u}} {k : S'.Kind} {v v' : S'.Arg k}
    {κ κ' : S'.Ret k → Tree S'.R X} (hv : v = v') (hκ : ∀ r, κ r = κ' r) :
    Tree.node (R := S'.R) ⟨k, v⟩ κ = Tree.node (R := S'.R) ⟨k, v'⟩ κ' :=
  proof_node_congr hv hκ

omit [Infinite 𝔸] in
/-- `destroy ℓ; r` is supported by names that have `ℓ` and support `r`. -/
theorem supports_destroyN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (destroyN ℓ r) :=
  proof_supports_destroyN hℓ hr

omit [Infinite 𝔸] in
/-- `let ℓ = newlock[R]; destroy ℓ; r` is supported by names that support `R` and `r`. -/
theorem supports_newlock_destroy {s : Set 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hR : Supports s R) (hr : Supports s r) :
    Supports s (newlockN R fun ℓ => destroyN ℓ r) :=
  proof_supports_newlock_destroy hR hr

/-- **The left side of `newlock-destroy` is safe** at `ret x`, with a part that has a part of the
precise formula `R`, for any result.  So the hypotheses of `EquivS.not_cut` and of
`EquivS.not_piSafe` hold of something. -/
theorem safeD_newlock_destroy_ret (hP : Precise sem R) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem R)
    (hj : Join pR p₀ p) (hR : Supports (↑D : Set 𝔸) R)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D
      (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p :=
  proof_safeD_newlock_destroy_ret hP hm hj hR hx

omit [Infinite 𝔸] in
/-- `acquire ℓ; r` is supported by names that have `ℓ` and support `r`. -/
theorem supports_acquireN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (acquireN ℓ r) :=
  proof_supports_acquireN hℓ hr

omit [Infinite 𝔸] in
/-- `release ℓ; r` is supported by names that have `ℓ` and support `r`. -/
theorem supports_releaseN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (releaseN ℓ r) :=
  proof_supports_releaseN hℓ hr

/-- **The left side of `acquire-release₁` is safe** at `ret x`, with a part that has the whole cell
of `ℓ`, not held, for a precise formula, for any result. -/
theorem safeD_acquire_release_ret {ℓ : 𝔸} (hP : Precise sem R) {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hℓ : ℓ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D
      (acquireN ℓ (releaseN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))) p :=
  proof_safeD_acquire_release_ret hP hfull hℓ hx

/-- **Equal pools do not have the same predicates of effects at `nb`**, nor at the others.  The left
side of `acquire-release₁` is equal as a pool to the right side, at each part with the whole cell
of `ℓ`, not held, with which both are safe; and it is `π`-safe for no `π`, with any part and for
any postconditions: its first segment ends at `acquire`, whose generator has no predicate. -/
theorem EquivSRev.not_piSafe_acquire (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivSRev M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p ∧
      ∀ (π : Pred) (Ψ : M.SegPred) (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
        (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D' : Finset 𝔸) (p' : Part 𝔸 W Fml),
        ¬ M.PiSafeRev sem Ψ (thrGen π) Q' Sp' D' (acquireN ℓ (releaseN ℓ r)) p' :=
  ⟨EquivSRev.acquire_release hW hE hsem hfull hs hs', fun _ _ _ _ _ _ =>
    not_piSafe_thr (k := .acquire) fun _ hg => hg⟩

/-- **Equal pools do not have the same predicates of effects at `ro` and at `det`.**  The left side
of `newlock-destroy` is equal as a pool to the right side, at each part with which both are safe,
and for `π` one of `ro` and `det` it is not `π`-safe, with any part and for any postconditions:
its first segment ends at `newlock`, whose generator has `nb` only.  The right side may be
`π`-safe: `ret x` is (`piSafe_ret`). -/
theorem EquivSRev.not_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) {π : Pred} (hπ : π ≠ .nb) :
    EquivSRev M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p ∧
      ∀ (Ψ : M.SegPred) (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
        (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D' : Finset 𝔸) (p' : Part 𝔸 W Fml),
        ¬ M.PiSafeRev sem Ψ (thrGen π) Q' Sp' D' (newlockN R fun ℓ => destroyN ℓ r) p' :=
  ⟨EquivSRev.newlock_destroy hW hE hsem hs hs', fun _ _ _ _ _ =>
    not_piSafe_thr (k := .newlock) fun _ hg => hπ hg⟩

end Pool

end SSA
