module

public import Silmaril.SSA.Refinement.UniformReserve.History.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.History

/-!
# Coinductive and path presentations of infinite marked runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Pool.PoolTraces.History

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {E : Env A W F X}

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Finset A × Cfg A S W F X × E.Q}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The coinductive test is exactly existence of one linked marked run. -/
theorem inf_iff_marked : (sys M sem E).Inf s ↔ ∃ r, Marked M sem s r :=
  Proofs.inf_iff_marked

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- A checkpoint cannot be repeated indefinitely. -/
theorem Marked.longer {r : ℕ → Checkpoint S E} (h : Marked M sem s r) :
    StrictMono (fun n => (r n).word.length) :=
  Proofs.longer h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- All earlier events are still present at a later checkpoint. -/
theorem Marked.grows {r : ℕ → Checkpoint S E} (h : Marked M sem s r) {i j : ℕ} (le : i ≤ j) :
    (r i).word <+: (r j).word :=
  Proofs.grows h le

omit [∀ k, Nominal A (S.Arg k)] in
/-- Each later permutation still realizes every earlier matched checkpoint. -/
theorem Matches.consistent [MulAction (FinPerm A) E.Q] {D : Finset A} {r r' : ℕ → Checkpoint S E}
    {t : Finset A × Cfg A S W F X × E.Q} (hr : Marked M sem s r) (ht : Marked M sem t r')
    (h : Matches D r r') :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ (∀ n, n ≤ f n) ∧
      ∀ j, ∃ π : FinPerm A, (∀ a ∈ D, π a = a) ∧
        ∀ i ≤ j, (r' i).word = (r (f i)).word.map (Event.rename π) :=
  Proofs.consistent hr ht h

end SSA.Pool.PoolTraces.History
