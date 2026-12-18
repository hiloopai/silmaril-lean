module

public import Silmaril.SSA.StageBatch.Defs
import Silmaril.Proofs.SSA.StageBatch.Lifted
import Silmaril.Proofs.SSA.StageBatch.Marked

/-! Independent batching proofs for Neel Krishnaswami's *ssa-v2*, §4.15(f).
See `docs/ssa/ssa-v2/comparisons/stage-batch.md`. -/

public section

universe u

namespace SSA.Pool.StageBatch

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

variable {H : Env 𝔸 W Fml (Y ⊕ A)} {x : H.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- The lifted loop cannot leave feedback in the outbox, including
after forks and arbitrary observer moves. No validity hypothesis is needed. -/
theorem lifted_out {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × H.Q}
    (hr : (sys M sem H).Reach (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p o, x) v)
    (s : 𝔸) (b : A) (r : Part 𝔸 W Fml) : v.2.1.out.val s ≠ some (Sum.inr b, r) :=
  Proofs.lifted_out hr s b r

variable {E : Env 𝔸 W Fml Y} {q : E.Q} {u₁ u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- An actual mark from the initial state with a marked infinite suffix
transfers with no prefix. The continuation is the original one even at zero. -/
theorem immediate (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hm : (sys M sem E).move (D, Cfg.one T t (Tree.dagger c a) p o, q) true u₂)
    (hi : (sys M sem E).Inf u₂) (m : ℕ) :
    let G := sys M sem (E.loop M sem c fun _ => False)
    ∃ D₂ σ₂ x₂,
      G.move (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false))
        true (D₂, σ₂, (x₂, true)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₂ (D₂, σ₂, x₂) ∧
      G.Inf (D₂, σ₂, (x₂, true)) :=
  Proofs.immediate hW ht hs hm hi m

/-- For every sufficiently large batch, match the two endpoints of
a chosen reachable marked move and continue marking after the gate opens.
The matching prefix need not be unmarked. -/
theorem marked_prefix (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u₁)
    (hm : (sys M sem E).move u₁ true u₂) (hi : (sys M sem E).Inf u₂) :
    let G := sys M sem (E.loop M sem c fun _ => False)
    ∃ n : ℕ, 0 < n ∧ ∀ m, n ≤ m → ∃ D₁ σ₁ x₁ b D₂ σ₂ x₂,
      G.Reach (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false))
        (D₁, σ₁, (x₁, b)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, σ₁, x₁) ∧
      G.move (D₁, σ₁, (x₁, b)) true (D₂, σ₂, (x₂, true)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₂ (D₂, σ₂, x₂) ∧
      G.Inf (D₂, σ₂, (x₂, true)) :=
  Proofs.marked_prefix hW ht hs hr hm hi

/-- From a sound single-thread loop with infinitely many marked moves,
every sufficiently large batch admits infinitely many marks at a strict gate. -/
theorem eventually_inf (hW : NomSepAlg.W1 𝔸 W) (ht : t ∈ D)
    (hs : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hi : (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c a) p o, q)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m, n ≤ m →
      (sys M sem (E.loop M sem c fun _ => False)).Inf
        (D, Cfg.one T t (Tree.rounds c m a) p o, ((cfg0 S Y, E.part q, q), false)) :=
  Proofs.eventually_inf hW ht hs hi

end SSA.Pool.StageBatch
