module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLawRelease

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawRelease.lean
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

variable {E : Env 𝔸 W Fml X} {t ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The relation is kept.**  The `acquire` and the `release` of the left are no step of the right. -/
theorem ar_isim : (sys M sem E).ISim (sys M sem E) (ARRel (S := S) sem E t ℓ r p) :=
  proof_ar_isim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem ARRel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ARRel sem E t ℓ r p n u v) : v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  ARRel.proof_same h

/-- **What `acquire ℓ; release ℓ; r` shows, `r` shows**, at each part with which both are safe.  The part
may have any share of the lock. -/
theorem LeS.acquire_release {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    LeS M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  LeS.proof_acquire_release hs hs'

/-- A table that agrees with a whole that has the whole cell of `ℓ`, not held, has `ℓ` free. -/
theorem free_of_full {T : Tbl 𝔸 W Fml} {z x p₀ p : Part 𝔸 W Fml} {R : Fml}
    (hA : T.Agree z) (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hx : Join p x z) :
    ∃ rℓ, T.lk.val ℓ = some (R, .free rℓ) :=
  proof_free_of_full hA hfull hx

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **With the whole cell, not held, the pool of the left comes by two steps to the pool of the
right**, knowing more: the lock is free, the `acquire` takes its part, and the `release` gives it
back. -/
theorem ar_sreach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q} {R : Fml}
    {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hF : Fits sem (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q) (D₂, Cfg.one T t r p o, q) :=
  proof_ar_sreach hfull hF

/-- **`acquire-release₁`.**  `acquire ℓ; release ℓ; r ≃ r`, at each part with the whole cell of `ℓ`, not
held, with which both are safe.  The thread may stop with a part of `Sp`. -/
theorem EquivS.acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    EquivS M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  EquivS.proof_acquire_release hW hE hsem hfull hs hs'

end Pool

end SSA
