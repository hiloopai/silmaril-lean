module

public import Silmaril.SSA.LocalDivergence.Runs.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Arrival

/-!
# Stationary limits and divergence at a named endpoint

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

/-- A single autonomous divergence from arbitrarily long bottom
cutoffs at one fixed pool. Neither the body nor the cut pools need
a typing; only the actual executions must be sound. -/
theorem limit_div (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) (hf : FiniteOutcomes M)
    (body : FunSupports (↑D : Set 𝔸) c) (arg : supp a ⊆ D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (known : Known E D σ q) (sound : Sound M sem E (D, σ, q))
    (cuts : ∀ n, (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c (fun _ => ⊥) n a) p, q)) :
    (sys M sem E).Div (D, σ, q) :=
  Proofs.limit_div hw hp he hs hf body arg ht known sound cuts

variable (H : UnifHypR M sem J J' sd c c' τ)
  (sq : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H sq in
/-- Replace just the distinguished thread of a sound target pool.
The test is autonomous divergence here, with the observer fixed. -/
theorem stationary (hf : FiniteOutcomes M) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c' (τ a), p))
    (hk : Known E D σ q) (sound : Sound M sem E (D, σ, q))
    (hd : (sys M sem E).Div (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Div (D, σ, q) :=
  Proofs.stationary H sq hf base arg mem ht hk sound hd

include H sq in
/-- A one-way body square valid on runs preserves divergence at
every named observer endpoint, even when τ drops private atoms. -/
theorem divAt (hf : FiniteOutcomes M) {T : Tbl 𝔸 W Fml} {o : Option Fml} (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {z : E.Q} (yes : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q z) :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q z :=
  Proofs.divAt H sq hf base arg mem st fit yes

end SSA.Pool.RunLimit
