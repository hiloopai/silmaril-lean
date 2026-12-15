module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawRelease.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `acquire-release₁` (equations.md 4.12; theorems.md (L2))

`acquire ℓ; release ℓ; r  ≃  r`, at each part with the whole cell of `ℓ`, not held, with which both are
safe.

* `ARRel`: the pool of the left and the pool of the right, along a run of the left.  Between the
  `acquire` and the `release` the left holds `ℓ`, and the right has it free with the part that the left
  took (`Held`).  The `release` gives that part back: the formula of the lock is precise, since the
  table is good.
* `ar_isim`: the relation is kept.  `LeS.acquire_release`: **what the left shows, the right shows**,
  with any share of the lock.
* `ar_sreach`: with the whole cell, not held, the lock is free; the pool of the left comes by its
  two steps to the pool of the right.
* `EquivS.acquire_release`: **the law.**  Without the whole cell it fails: with a share, the lock may
  be held by the environment for good, and then the left does nothing and the right runs `r`.
-/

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

/-- The pool of `acquire ℓ; release ℓ; r` and the pool of `r`, along a run of the first. -/
inductive ARRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t ℓ : 𝔸)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `acquire` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      ARRel sem E t ℓ r p 2
        (D, ⟨T, FMap.single t (acquireN ℓ (releaseN ℓ r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (r, p), tk, out, rest⟩, q)
  /-- between the `acquire` and the `release` -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {Rf : Fml} {rℓ p₁ : Part 𝔸 W Fml} : D' ⊆ D →
      T.lk.val ℓ = some (Rf, .held) → Held sem ℓ Rf rℓ p₁ p →
      ARRel sem E t ℓ r p 1 (D, ⟨T, FMap.single t (releaseN ℓ r, p₁), tk, out, rest⟩, q)
        (D', ⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (r, p), tk, out, rest⟩, q)
  /-- after the `release` -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : v.1 ⊆ u.1 → v.2 = u.2 →
      ARRel sem E t ℓ r p 0 u v

end Pool

end SSA
