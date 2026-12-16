module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Runs
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Blocking

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

open DeadlockOutcomes

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- With a still observer the older open blocking test splits into two may-events. -/
theorem blockedAt_iff (fit : Fits sem σ g)
    (nf : ∀ {B K τ}, RunG M sem g D σ B K τ → ¬ LFault M sem K τ) :
    BlockedAt M sem (Pool.Env.still X g) D σ .unit .unit ↔
      StuckAt M sem (Pool.Env.still X g) D σ .unit .unit ∨ ReachesEmpty M sem g D σ :=
  Proofs.blockedAt_iff fit nf

/-- The scheduler sees both ways of blocking. This version needs no I0. -/
theorem Related.blocking (hE : M.Equivariant) {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hinit : Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      BlockedAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit :=
  Proofs.blocking hE hinit

end SSA.Refinement.ClosedOutcomes
