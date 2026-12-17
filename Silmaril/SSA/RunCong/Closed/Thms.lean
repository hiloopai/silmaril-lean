module

public import Silmaril.SSA.RunCong.Closed.Transfer.Thms
public import Silmaril.SSA.RunCong.Closed.Names.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Framed

/-!
# Closed scheduler adequacy on runs

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.15, row 7,
at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`. Independent Silmaril proofs,
17 December 2026. See the [proof index](../../../../docs/ssa/ssa-v2/comparisons/run-cong-closed.md).
-/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

variable {h f : W}

/-- Every compatible token-free frame gives a fault-free scheduler run
semantics. The return post may depend on the known names. -/
theorem ValidRuns.not_faults_closed (eqv : M.Equivariant)
    (hv : ValidRuns M sem Q (fun _ => ∅) s c (h, emp)) (hj : Join h f w) :
    ¬ M.withSched.Faults (run (St.init c.forget)) w :=
  RunCong.Closed.Proofs.not_faults_closed eqv hv hj

/-- Fault-free inclusion in both directions forces equality. -/
theorem OutLe.antisymm {α : Type u} {l r : Option (Set α)} (lr : OutLe l r) (rl : OutLe r l) :
    l = r :=
  RunCong.Closed.Proofs.antisymm lr rl

/-- (P6) for ordinary outcomes in every compatible frame. No I0 is needed. -/
theorem LeRet.out_closed_runs (eqv : M.Equivariant) (ni : M.NoInvent)
    (le : LeRet M sem s c d (h, emp)) (hj : Join h f w) :
    OutLe (M.withSched.out (run (St.init c.forget)) w)
      (M.withSched.out (run (St.init d.forget)) w) :=
  RunCong.Closed.Proofs.out_closed eqv ni le hj

/-- (P6) for mutual refinement, with the original fault exclusion. -/
theorem EquivRet.out_closed_runs (eqv : M.Equivariant) (ni : M.NoInvent)
    (eq : EquivRet M sem s c d (h, emp)) (hj : Join h f w) :
    M.withSched.out (run (St.init c.forget)) w = M.withSched.out (run (St.init d.forget)) w ∧
      ¬ M.withSched.Faults (run (St.init c.forget)) w :=
  ⟨(LeRet.out_closed_runs eqv ni eq.1 hj).antisymm (LeRet.out_closed_runs eqv ni eq.2 hj),
    eq.1.valid.not_faults_closed eqv hj⟩

/-- (P6) for out⁺. Both sides are valid by the source order itself.
No support bounds on the owned state or frame are needed. -/
theorem LeRet.outPlus_closed_runs (eqv : M.Equivariant) (ni : M.NoInvent)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (le : LeRet M sem s c d (h, emp)) (hj : Join h f w) :
    OutLe (M.withSched.outPlus (run (St.init c.forget)) w)
      (M.withSched.outPlus (run (St.init d.forget)) w) :=
  RunCong.Closed.Proofs.outPlus_closed eqv ni h0 le hj

/-- (P6) for out⁺ and mutual refinement. Neither endpoint can fault. -/
theorem EquivRet.outPlus_closed_runs (eqv : M.Equivariant) (ni : M.NoInvent)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (eq : EquivRet M sem s c d (h, emp)) (hj : Join h f w) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      M.withSched.outPlus (run (St.init d.forget)) w ∧
      ¬ M.withSched.Faults (run (St.init c.forget)) w :=
  ⟨(LeRet.outPlus_closed_runs eqv ni h0 eq.1 hj).antisymm
    (LeRet.outPlus_closed_runs eqv ni h0 eq.2 hj), eq.1.valid.not_faults_closed eqv hj⟩

end SSA.Pool
