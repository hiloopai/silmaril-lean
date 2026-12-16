module

public import Silmaril.SSA.Refinement.Context.Cut.Defs
import Silmaril.Proofs.SSA.Refinement.Context.Reserve
import Silmaril.Proofs.SSA.Refinement.Context.Heads
import Silmaril.Proofs.SSA.Refinement.Context.Cut
import Silmaril.Proofs.SSA.Refinement.Context.Countdown

/-!
# Finite cuts for joint deadlock

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
A single bound works for all larger cuts and all fallback programs.
-/

public section

namespace SSA.Refinement.Context

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

/-- Fix the final shadow and a budget for the path before choosing how many
rounds to leave unused. Works even with a thread at bottom. -/
theorem cut_reserve {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∀ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1 →
      ∃ (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)) (n : ℕ), PRel (Bnd (Tree.dagger c)) InlRel σ₀' u'.2.1 ∧
        ∀ (k : ℕ) (d : A → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Cfg 𝔸 S W Fml Y),
          PRel (CutGE c d (n + k)) InlRel σ₀ τ → ∃ τ',
            (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
              PRel (CutGE c d k) InlRel σ₀' τ' :=
  Proofs.cut_reserve hr

variable {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)}

/-- Replay with exactly the final names and observer state. Parts, tables,
tokens, outbox and all live roots match. The remaining trees may differ. -/
theorem cut_heads {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (run : (sys M sem E).Reach u v) (shadow : PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1)
    (nb : ¬ v.2.1.AtBot) :
    ∃ n : ℕ, ∀ (d : A → Tree (thrSigF 𝔸 Fml S).R Y) τ, PRel (CutGE c d n) InlRel σ₀ τ →
      ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (v.1, τ', v.2.2) ∧
        PRel (Head (fun _ _ => True) Eq) Eq τ' v.2.1 :=
  Proofs.cut_heads run shadow nb

variable {σ τ : Cfg 𝔸 S W Fml Y}

/-- Use (X2) with the root test carried directly by the pool relation. -/
theorem same_dead {D : Finset 𝔸} {q : E.Q}
    (h : PRel (Head (fun _ _ => True) Eq) Eq τ σ) (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem E).Dead (D, τ, q) :=
  Proofs.same_dead h hd

variable {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}

/-- Every particular stuck observation already occurs in every sufficiently long cut.
No typing, equivariance, progress, or branch-finiteness hypothesis is needed. -/
theorem cut_stuck (obs : StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    ∃ n : ℕ, ∀ (m : ℕ), n ≤ m → ∀ d, StuckAt M sem E D (Cfg.one T t (Tree.cutOff c d m a) p o) q q' :=
  Proofs.cut_stuck obs

namespace Countdown

open Observations.Examples

/-- Restarting any finite number of times leaves the same waiting thread. -/
theorem loop_waits (n : ℕ) : stuck (Tree.dagger body n) := by
  rw [Proofs.countdown]
  exact wait_dead.2.2

/-- With bottom fallback, exactly the cuts that expose the final action detect deadlock. -/
theorem cut_iff (m n : ℕ) : stuck (Tree.cutOff body (fun _ => ⊥) m n) ↔ n < m :=
  Proofs.countdown_cut m n

end Countdown
end SSA.Refinement.Context
