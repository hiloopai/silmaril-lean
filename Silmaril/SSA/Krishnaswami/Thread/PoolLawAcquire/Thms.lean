module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLawAcquire

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAcquire.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

/-- The safety of `acquire m; acquire ℓ; r` gives it. -/
theorem AcqThen.of_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {m ℓ : 𝔸}
    {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D (acquireN m (acquireN ℓ r)) p) : AcqThen sem m ℓ p :=
  AcqThen.proof_of_safeD hs

variable {E : Env 𝔸 W Fml X} {t ℓ m : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The relation is kept.**  The first `acquire` of the left is no step of the right; its second is
the two of the right. -/
theorem aa_isim (hA : AcqThen sem m ℓ p) :
    (sys M sem E).ISim (sys M sem E) (AARel (S := S) sem E t ℓ m r p) :=
  proof_aa_isim hA

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem AARel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : AARel sem E t ℓ m r p n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  AARel.proof_same h

/-- **What `acquire ℓ; acquire m; r` shows, `acquire m; acquire ℓ; r` shows**, at each part with which both
are safe. -/
theorem LeS.acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    LeS M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  LeS.proof_acquire_acquire hs hs'

/-- **`acquire-acquire`.**  `acquire ℓ; acquire m; r ≃ acquire m; acquire ℓ; r`, at each part with which
both are safe.  The thread may stop with a part of `Sp`. -/
theorem EquivS.acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    EquivS M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  ⟨LeS.acquire_acquire hs hs', LeS.acquire_acquire hs' hs⟩

end Pool

end SSA
