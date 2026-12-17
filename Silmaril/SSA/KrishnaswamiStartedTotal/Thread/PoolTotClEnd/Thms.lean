module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClDead.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClEnd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClEnd

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClEnd.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (ThrPost TotClBelow noHeld_world
  sound_all divAt_still_more stuckAt_still_more validRuns_run_triple
  diverges_closed_iff_divAt_runs blocked_closed_iff_stuckAt_runs)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

/-- **A pool with the invariant comes to no fault**, beside an environment with names that it
fits, from a state whose names are known. -/
theorem GoodCl.sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : GoodCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Sound M sem E (D, σ, q) :=
  GoodCl.proof_sound hW hM hE hI hsem hG hK hfit

/-- Exclude autonomous divergence and stuck runs beside a still observer with no held locks. -/
theorem GoodCl.quiet (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} (hg : NoHeld g) (hG : GoodCl M sem lvl D σ Rk)
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (hfit : Fits sem σ g) :
    ¬ DivAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit ∧
      ¬ StuckAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit :=
  GoodCl.proof_quiet hW hM hE hI hsem hg hG hK hfit

/-- From top level, empty lockset and an empty stop post, obtain the framed scheduler triple and
exclude divergence and blocking. -/
theorem TotCl.run_tripleTotal (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      TotCl M sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  TotCl.proof_run_tripleTotal hW1 hM hE hI hsem hnb h𝒬 H

end SSA.V5f8fd950.SC.Pool
