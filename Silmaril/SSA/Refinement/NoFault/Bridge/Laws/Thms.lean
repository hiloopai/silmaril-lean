module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Laws

/-!
# Additional observations in indexed law proofs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.3, 4.11–4.12 (O3), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. Adapts his change-of-names proof and
two lock steps from `SC/Thread/PoolLaw.lean` and `PoolLawNewlock.lean`.
The transfer of the additional tests on the no-fault domain is new.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {E : Pool.Env A W F X} {q : E.Q} {D K : Finset A} {σ σ' : Cfg A S W F X}
  {t : A} {R : F} {r : Tree (thrSigF A F S).R X} {p : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Extend an indexed simulation by matching each additional test on reachable
related pairs. The match may take further transitions to the same observer endpoint. -/
theorem poolOrder_of_isim
    {Rel : ℕ → Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    (sim : (sys M sem E).ISim (sys M sem E) Rel)
    (same : ∀ n u v, Rel n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (extra : ∀ n u v, (sys M sem E).Reach (D, σ, q) u → (sys M sem E).Reach (D, σ', q) v →
      Rel n u v → ∀ H ∈ tests, u.2.1.pool.dom ≠ ∅ → ¬ u.2.1.AtBot →
        H u.2.1 (Disabled (sys M sem E) u) → At M sem H E v.1 v.2.1 v.2.2 u.2.2)
    {n : ℕ} (hr : Rel n (D, σ, q) (D, σ', q)) :
    PoolOrder M sem tests E D σ σ' q :=
  BridgeProofs.isim sim same extra hr

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- At a fitting, locally fault-free root, creating then destroying a fresh
lock reaches the same table, part, token and observer. Knowledge may grow. -/
theorem newlock_destroy_steps {T : Tbl A W F} {o : Option F}
    (nf : ¬ LFault M sem D (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o))
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) :=
  BridgeProofs.lock_steps nf hF

/-- A supported temporary lock is fault-free when the split is precise
and available and the continuation belongs to the domain. -/
theorem Domain.newlock_destroy (hs : Domain M sem Sp D r p)
    (support : Supports (↑D : Set A) (newlockN R fun ℓ => destroyN ℓ r))
    (precise : Precise sem R) (split : ∃ pc pp, pc ∈ sem R ∧ Join pc pp p) :
    Domain M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) p :=
  BridgeProofs.domain_lock hs support precise split

variable [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hsem : ∀ (π : FinPerm A) (φ : F) (v : Part A W F), v ∈ sem φ → π • v ∈ sem (π • φ))

include hw he hsem in
/-- The **upper** pool steps to the lower one, possibly learning names. All
tests are preserved, including tests that depend on the exact configuration. -/
theorem poolOrder_of_sreach (hk : Known E D σ q) (hk' : Known E D σ' q)
    (pre : (sys M sem E).SReach (D, σ', q) (K, σ, q)) :
    PoolOrder M sem tests E D σ σ' q :=
  BridgeProofs.sreach hw he hsem hk hk' pre

include hw he hsem in
/-- Both directions for tests that require a disabled system. This law
needs neither action persistence nor factorization of the tests. -/
theorem newlock_destroy (hd : ∀ H ∈ tests, ∀ τ b, H τ b → b)
    (hs : Domain M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : Domain M sem Sp D r p) :
    NoFault.Order M sem tests Sp D (newlockN R fun ℓ => destroyN ℓ r) r p ∧
      NoFault.Order M sem tests Sp D r (newlockN R fun ℓ => destroyN ℓ r) p :=
  BridgeProofs.newlock_destroy hw he hsem hd hs hs'

include hw he hsem in
/-- O3 for a temporary lock with exactly the five observations of §4.11. -/
theorem EquivS.newlock_destroy
    (hs : Domain M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : Domain M sem Sp D r p) :
    NoFault.EquivS M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p :=
  NoFault.newlock_destroy hw he hsem (by rintro _ rfl _ _ h; exact h) hs hs'

end SSA.Refinement.NoFault
