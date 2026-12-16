module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami599.Thread.UnitSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitSeq.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# Sequencing for the predicates of a unit (notes/concurrent/hiding.md (c2), `;`)

The laws that the effect rules use of a predicate, for the predicates read on what the pool shows
(`Thread/UnitPred.lean`).  This file has sequencing for `ro`.

* `RoU.safe`: a tree with `ro` of the unit is safe.
* `roU_ret`, `roU_bot`: `ret x` and `⊥` have `ro` of the unit.
* `RoU.bind`: **`;` for `ro`.**  If the unit of `c` has `ro` at `p`, and the unit of `d x` has `ro`
  at `p` for each `x` with `c ≃ ret x` at `p`, then the unit of `c ; d` has `ro` at `p`.  The second
  tree is asked at the part of the entry: a unit with `ro` that ends leaves the part as it was.
  The proof is sequencing on the left for `≃` (`Pool.Equiv.bind_left`): `c ; d ≃ ret x ; d`, which
  is `d x`, or `c ; d ≃ ⊥ ; d`, which is `⊥`.

Not here: sequencing for `nb` and `det`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- A tree with `ro` of the unit is safe, for any result. -/
theorem RoU.safe {c : Tree (thrSigF 𝔸 Fml S).R X} (h : RoU M sem Sp D c p) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D c p :=
  RoU.proof_safe h

/-- `ret x` has `ro` of the unit, if the names known support it. -/
theorem roU_ret {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    RoU M sem Sp D (Tree.ret x) p :=
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.ret x) p := Machine.safeD_retRev hx trivial
  Or.inl ⟨x, LeSRev.refl hs, LeSRev.refl hs⟩

/-- `⊥` has `ro` of the unit. -/
theorem roU_bot : RoU M sem Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
    Machine.safeD_botRev _ _ _ _
  Or.inr ⟨LeSRev.refl hs, LeSRev.refl hs⟩

/-- **`;` for `ro` of the unit.**  The second tree is asked at the part of the entry, at each
result `x` that the pool of the first shows. -/
theorem RoU.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R X} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RoU M sem (fun _ => ∅) D c p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hk : ∀ x, EquivRev M sem D c (Tree.ret x) p → RoU M sem Sp D (d x) p) :
    RoU M sem Sp D (Tree.bind c d) p :=
  RoU.proof_bind hW hM hE hI hsem hd hsd hc hs hk

end Pool

end SSA
