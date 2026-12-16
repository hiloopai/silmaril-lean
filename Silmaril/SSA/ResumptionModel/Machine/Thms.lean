module

public import Silmaril.SSA.ResumptionModel.Machine.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Machine

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)

theorem treeTransition_covariant : Covariant (E.nenv hN) (treeTransition Fml X hE hI hW hN) :=
  Proofs.treeTransition_covariant Fml X hE hI hW hN

theorem treeTransition_fitting (i : Test 𝔸 W) (t : Threads 𝔸 Fml S X) :
    (treeTransition Fml X hE hI hW i.named t).1.1 i.pos = first M t i :=
  Proofs.treeTransition_fitting Fml X hE hI hW i t

theorem treeTransition_bound :
    EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) (treeTransition Fml X hE hI hW hN) :=
  Proofs.treeTransition_bound Fml X hE hI hW hN

/-- In a single named environment, the actual trees have a unique interpretation. -/
theorem tree_denotation :
    ∃ (Z : Type u) (_ : Nominal 𝔸 Z) (b : Transition Fml X Z (E.nenv hN)),
      Covariant (E.nenv hN) b ∧ EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) b ∧
      (∀ (Y : Type u) [Nominal 𝔸 Y] (a : Transition Fml X Y (E.nenv hN)),
        Covariant (E.nenv hN) a → EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) a →
        ∃! f : Arrow 𝔸 Y Z, SegmentHom (E.nenv hN) a b f) ∧
      ∃! f : Arrow 𝔸 (Threads 𝔸 Fml S X) Z, SegmentHom (E.nenv hN)
        (treeTransition Fml X hE hI hW hN) b f :=
  Proofs.tree_denotation Fml X hE hI hW hN

theorem waitBound_exitCode (S : ActSig.{u}) :
    WaitBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) :=
  Proofs.waitBound_exitCode hN S

/-- A countable path alphabet, name set and position space suffice. -/
theorem countable_treeTransition [Countable 𝔸] [Countable (Σ a, S.R a)]
    [Countable W] [Countable E.FsQ] :
    WaitBound ℕ (E.nenv hN) ∧ EndBound ℕ (E.nenv hN) (treeTransition Fml X hE hI hW hN) :=
  Proofs.countable_treeTransition Fml X hE hI hW hN

variable (𝔸 W)

/-- Even with a constant empty frame, a single name-free move can distinguish
more positions than any proposed machine-only bound. -/
theorem no_uniform_wait_bound (K : Type u) :
    ∃ (E : Env 𝔸 W) (_ : MulAction (FinPerm 𝔸) E.Q) (h : E.Named ∅),
      ¬ WaitBound K (E.nenv h) :=
  Proofs.no_uniform_wait_bound 𝔸 W K

end Silmaril.SSA.ResumptionModel
