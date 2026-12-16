module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.Proofs.SSA.Refinement.BaseProgress.Progress

/-!
# A run-valid tree with no thread nodes cannot jointly deadlock

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.8
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. The corollary for run
validity is explicit at `259dd30857d2f9188fbfc7e00497ddec75556af3`.
See `NOTICES/KrishnaswamiSSA`. These are independent proofs for his SC pools.
-/

public section

namespace SSA.Refinement.BaseProgress

universe u

open Nom Pool
open scoped ProdAlg

variable {A F X : Type u} [DecidableEq A] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Ret k)]
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

/-- Testing the outer tag at every node is equivalent to being a lift.
This is equality of trees, even for infinite trees with branching. -/
theorem acts_base_iff [∀ k, Nominal A (S.Arg k)] [Nominal A X] :
    Machine.Acts (fun a => Sum.isLeft a.kind) c ↔ ∃ b : Tree S.R X, c = Tree.thrF b :=
  Proofs.acts_base_iff

variable [Infinite A] {W : Type u} [NomSepAlg A W]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F X}
  {t : A} {q q' : E.Q} {T : Tbl A W F} {o : Option F}
  {v : Finset A × Cfg A S W F X × E.Q}

/-- Under I0, if the reached pool is live, off bottom and locally fault-free,
there is an internal step with names fresh for the *current* reservation.
The observer need not move. Only the endpoint needs the fault check. -/
theorem enabled (h0 : ∀ a w, M.step a w ≠ some ∅)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q))
    (run : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v)
    (nf : ¬ LocalOutcomes.LocalFault M sem v.1 v.2.1) (live : v.2.1.pool.dom ≠ ∅)
    (nb : ¬ v.2.1.AtBot) : ∃ w, (sys M sem E).step v w :=
  Proofs.enabled h0 fit run nf live nb

/-- Exclude joint deadlock at any endpoint of this observer. There is
no name support, machine equivariance or observer symmetry premise. -/
theorem not_stuckAt (h0 : ∀ a w, M.step a w ≠ some ∅)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q))
    (free : NoFault.Free M sem E (D, Cfg.one T t (Tree.thrF b) p o, q)) :
    ¬ StuckAt M sem E D (Cfg.one T t (Tree.thrF b) p o) q q' := by
  rintro ⟨K, σ, run, live, nb, dead⟩
  obtain ⟨w, st⟩ := enabled h0 fit run (free _ run) live nb
  exact dead w (.inl st)

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {s : Finset A} {Post : Finset A → Set (X × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- The proposed nonblocking predicate on the no-fault domain.
Nothing is required of the table or tokens beyond the usual start and fit. -/
theorem avoids (h0 : ∀ a w, M.step a w ≠ some ∅)
    (h : NoFault.Domain M sem Sp s (Tree.thrF b) p) :
    NoFault.Avoids M sem {Observations.dead} Sp s (Tree.thrF b) p := by
  rintro E _ D q t T o sub start stop fit _ rfl q'
  exact not_stuckAt h0 fit (h.free E D q t T o sub start stop fit)

/-- The §§4.4, 4.8 corollary for the linear triple on runs, with arbitrary
return and stop posts. Neither the triple nor this conclusion excludes divergence. -/
theorem avoids_of_validRuns (h0 : ∀ a w, M.step a w ≠ some ∅)
    (base : Machine.Acts (fun a => Sum.isLeft a.kind) c)
    (valid : ValidRuns M sem Post Sp s c p) :
    NoFault.Avoids M sem {Observations.dead} Sp s c p := by
  obtain ⟨b, rfl⟩ := acts_base_iff.mp base
  exact avoids h0 (RunOrder.domain valid)

end SSA.Refinement.BaseProgress
