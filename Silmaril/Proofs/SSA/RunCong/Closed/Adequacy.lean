module

public import Silmaril.SSA.RunCong.Closed.Simulation.Thms

public section

namespace SSA.Pool.RunCong.Closed.Proofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

open Refinement.ClosedOutcomes

theorem outPlus_eq (eqv : M.Equivariant) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hr : RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p)) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      some (closedPlus M sem t g D (Cfg.closed t c p)) := by
  have inv := RelRuns.iff_related.mp hr
  rw [Machine.outPlus, out_eq_some (inv.excludes_faults eqv), Option.map_some]
  apply congrArg some
  ext obs
  rcases obs with _ | (_ | r)
  · simpa [closedPlus] using
      (inv.blocked_iff eqv).trans (or_iff_left (not_reachesEmpty h0))
  · simpa [closedPlus] using inv.divergence eqv
  · simpa [closedPlus] using inv.exits eqv (o := r)

end SSA.Pool.RunCong.Closed.Proofs
