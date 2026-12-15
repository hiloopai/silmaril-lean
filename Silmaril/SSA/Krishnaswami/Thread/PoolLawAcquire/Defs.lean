module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAcquire.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `acquire-acquire` (equations.md 4.12; theorems.md (L2))

`acquire ℓ; acquire m; r  ≃  acquire m; acquire ℓ; r`, at each part with which both are safe.

* `AcqThen sem m ℓ p`: what the safety of `acquire m; acquire ℓ; r` with `p` gives: `p` has a share of `m`, not
  held, and after an `acquire` of `m` the part has a share of `ℓ`, not held.
* `AARel`: the pool of the left and the pool of the right, along a run of the left.  After its
  first `acquire` the left holds `ℓ`, and the right has it free with the part that the left took
  (`Held`); the right has taken no step.  When the left acquires `m`, the right acquires `m` and then
  `ℓ`, and the two pools are the same: they fit with the same whole, which determines the part of
  the thread.  If the left never acquires `m`, the right has done nothing, and it shows what the
  left shows: a thread that holds a lock stops moves of the environment, and makes none.
* `aa_isim`: the relation is kept.
* `LeS.acquire_acquire`, `EquivS.acquire_acquire`: **the law.**  The other direction is the same, with
  the two locks exchanged.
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

/-- The part `p` has a share of `m`, not held, and after an `acquire` of `m` the part has a share of `ℓ`,
not held. -/
def AcqThen (sem : Fml → Set (Part 𝔸 W Fml)) (m ℓ : 𝔸) (p : Part 𝔸 W Fml) : Prop :=
  ∃ (cm : LCell Fml) (x₀ : Part 𝔸 W Fml), cm.held = false ∧ Join x₀ (cell W m cm) p ∧
    ∀ pR ∈ sem cm.fml, ∀ y₁ y, Join x₀ (cell W m (cm.setHeld true)) y₁ → Join y₁ pR y →
      ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) y

/-- The pool of `acquire ℓ; acquire m; r` and the pool of `acquire m; acquire ℓ; r`, along a run of the
first. -/
inductive AARel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t ℓ m : 𝔸)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the first `acquire` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      AARel sem E t ℓ m r p 2
        (D, ⟨T, FMap.single t (acquireN ℓ (acquireN m r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (acquireN m (acquireN ℓ r), p), tk, out, rest⟩, q)
  /-- the left holds `ℓ`, and the right has taken no step -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} {Rf : Fml} {rℓ p₁ : Part 𝔸 W Fml} : D' ⊆ D →
      supp rℓ ⊆ D → T.lk.val ℓ = some (Rf, .held) → Held sem ℓ Rf rℓ p₁ p →
      AARel sem E t ℓ m r p 1 (D, ⟨T, FMap.single t (acquireN m r, p₁), tk, out, rest⟩, q)
        (D', ⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (acquireN m (acquireN ℓ r), p), tk, out, rest⟩,
          q)
  /-- both hold the two locks -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : v.1 ⊆ u.1 → v.2 = u.2 →
      AARel sem E t ℓ m r p 0 u v

end Pool

end SSA
