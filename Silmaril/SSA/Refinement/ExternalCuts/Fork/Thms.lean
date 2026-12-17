module

public import Silmaril.SSA.Refinement.ExternalCuts.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

import Silmaril.Proofs.SSA.Refinement.ExternalCuts.Fork

/-!
# External cuts beside a diverging parent

These lemmas use Neel Krishnaswami's ssa-v2 SC pool and fifth observation.
-/

public section

universe u

namespace SSA.ExternalCuts

open Nom Pool SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
  {E : Pool.Env 𝔸 W Fml X} {P Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

variable [Nominal 𝔸 X]

/-- If both continuations diverge immediately, no external cut is reached. -/
theorem allCuts_fork_bot_bot (test : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) :
    AllCuts M sem Sp s (forkN (X := X) P Q ⊥ (fun _ => ⊥)) p test :=
  Proofs.allCuts_fork_bot_bot test

variable [∀ k, Nominal 𝔸 (S.Arg k)]

/-- A safe fork can take a fresh step beside the given environment. -/
theorem fork_progress {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {q : E.Q}
    {r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}
    (hG : GoodRev M sem D σ (E.part q)) (ht : σ.pool.val t = some (forkN P Q c r, p)) :
    ∃ D' σ' a pc z, (sys M sem E).step (D, σ, q) (D', σ', q) ∧
      σ'.pool.val a = some (c, pc) ∧ (∃ pp, σ'.pool.val t = some (r a, pp)) ∧
      σ'.lk = σ.lk ∧ FitsAt sem σ' (E.part q) z :=
  Proofs.fork_progress hG ht

/-- A safe fork with a diverging parent cannot exhibit joint deadlock, even
when its child waits forever for a move by the environment. -/
theorem neverStuck_fork_bot
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s (forkN P Q c (fun _ => ⊥)) p) :
    NeverStuck M sem Sp s (forkN P Q c (fun _ => ⊥)) p :=
  Proofs.neverStuck_fork_bot hs

/-- At **any** share, a safe acquire/release in the child refines omission on
runs if the parent diverges immediately. Both sides must be safe for the split. -/
theorem leR_fork_acquire_release {ℓ : 𝔸}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (forkN P Q (acquireN ℓ (releaseN ℓ c)) (fun _ => ⊥)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp s (forkN P Q c (fun _ => ⊥)) p) :
    LeR M sem Sp s (forkN P Q (acquireN ℓ (releaseN ℓ c)) (fun _ => ⊥))
      (forkN P Q c (fun _ => ⊥)) p :=
  Proofs.leR_fork_acquire_release hW hM hE hI hsem hSp hs hs'

end SSA.ExternalCuts
