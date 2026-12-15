module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLawNewlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawNewlock.lean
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

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The relation is kept.**  The `newlock` and the `destroy` of the left are no step of the right. -/
theorem nd_isim : (sys M sem E).ISim (sys M sem E) (NDRel (S := S) E t R r p) :=
  proof_nd_isim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem NDRel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : NDRel E t R r p n u v) : v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  NDRel.proof_same h

/-- **The pool of the left comes by two steps to the pool of the right**, knowing more: the
`newlock`, with a lock that is new, and the `destroy`. -/
theorem nd_sreach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) :=
  proof_nd_sreach hs hF

/-- **`newlock-destroy`.**  `let ℓ = newlock[R]; destroy ℓ; r ≃ r`, at each part with which both are safe.
The thread may stop with a part of `Sp`. -/
theorem EquivS.newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    EquivS M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p :=
  EquivS.proof_newlock_destroy hW hE hsem hs hs'

end Pool

end SSA
