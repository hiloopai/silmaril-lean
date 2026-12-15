module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawNewlock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `newlock-destroy` (equations.md 4.12; theorems.md (L2))

`let ℓ = newlock[R]; destroy ℓ; r  ≃  r`, at each part with which both are safe.

* `NDRel`: the pool of the left and the pool of the right, along a run of the left.  At the start
  both have the table of the start.  After the `newlock` the left has the lock `ℓ`, free with the
  part `pR` that the node took, and its thread has the whole cell; the right has the table without
  `ℓ`.  The environment has no cell of `ℓ`, so each of its moves is a move beside the right.  The
  `destroy` gives `pR` back: the two pools are the same, and the left knows more names.
* `nd_isim`: the relation is kept, with the two steps of the left as no step of the right.
* `nd_sreach`: the pool of the left comes by its two steps to the pool of the right, knowing the
  lock besides.
* `EquivS.newlock_destroy`: **the law.**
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

/-- `destroy ℓ; r` -/
noncomputable abbrev destroyN (ℓ : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => r

/-- `let ℓ = newlock[R]; r ℓ` -/
noncomputable abbrev newlockN (R : Fml) (r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .newlock, R⟩ : (thrSigF 𝔸 Fml S).Act) r

/-- The pool of `let ℓ = newlock[R]; destroy ℓ; r` and the pool of `r`, along a run of the first.  The
index is the number of steps that the first has to take before the two are the same. -/
inductive NDRel (E : Env 𝔸 W Fml X) (t : 𝔸) (R : Fml) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `newlock` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      NDRel E t R r p 2
        (D, ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (r, p), tk, out, rest⟩, q)
  /-- between the `newlock` and the `destroy` -/
  | mid {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} {ℓ : 𝔸} {pR p₀ p₁ : Part 𝔸 W Fml} : D' ⊆ D →
      T.lk.val ℓ = some (R, .free pR) → Join p₀ (cell W ℓ (LCell.full false R)) p₁ →
      Join p₀ pR p →
      NDRel E t R r p 1 (D, ⟨T, FMap.single t (destroyN ℓ r, p₁), tk, out, rest⟩, q)
        (D', ⟨T.lkDel ℓ, FMap.single t (r, p), tk, out, rest⟩, q)
  /-- after the `destroy` -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : v.1 ⊆ u.1 → v.2 = u.2 →
      NDRel E t R r p 0 u v

end Pool

end SSA
