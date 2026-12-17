module

public import Silmaril.SSA.LocalDivergence.Runs.Tree.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Arrival

/-!
# Endpoint divergence under replacement in an arbitrary pool

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {p : Part 𝔸 W Fml}

variable (H : UnifHypR M sem J J' sd c c' τ)
  (sq : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H sq in
/-- A one-way square preserves divergence at the exact observer endpoint.
Soundness of the pool with the target loop suffices. Soundness of the
source pool follows by finite comparison. No structural guard on forks. -/
theorem divAt_setThr (hf : FiniteOutcomes M) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p)) (hk : Known E D σ q)
    (safe : Sound M sem E (D, σ.setThr t (Tree.dagger c' (τ a)) p, q))
    {z : E.Q} (yes : DivAt M sem E D σ q z) :
    DivAt M sem E D (σ.setThr t (Tree.dagger c' (τ a)) p) q z :=
  Proofs.divAt_setThr H sq hf base arg mem ht hk safe yes

end SSA.Pool.RunLimit
