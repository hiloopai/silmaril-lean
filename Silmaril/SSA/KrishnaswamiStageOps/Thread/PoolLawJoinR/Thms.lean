module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Thread.PoolLawJoinR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawJoinR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **Where the pool of the left is dead, the pool of the right comes, by at most one `join`, to a
dead state.** -/
theorem JJRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JJRel sem E t a b r p n u v)
    (hG : Sound M sem E u) (hG' : Sound M sem E v) (hK : Known E u.1 u.2.1 u.2.2)
    (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' :=
  JJRel.proof_dead hW hE hsem h hG hG' hK hK' hne hd

/-- **`join a; join b; r ≤ join b; join a; r` on runs**, at each part with which both are safe. -/
theorem LeR.join_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  LeR.proof_join_join hW hE hsem hSp hs hs'

/-- **`join-join`, on runs.**  `join a; join b; r ≃ join b; join a; r`, at each part with which both are
safe.  The thread may stop with a part of `Sp`. -/
theorem EquivR.join_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    EquivR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  ⟨LeR.join_join hW hE hsem hSp hs hs', LeR.join_join hW hE hsem hSp hs' hs⟩

end Pool

end SSA
