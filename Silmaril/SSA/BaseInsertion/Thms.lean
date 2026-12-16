module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Trip
import Silmaril.Proofs.SSA.BaseInsertion.Failure

/-!
# The receiver-only condition in S4

New counterexamples for Neel Krishnaswami's *ssa-v2*, theory and proof §1.6,
in his pinned base judgment. The only changed contract is allocation.
Its validity is `SSA.BaseStructure.Weakening.specs_valid`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-v2/comparisons/base-insertion.md`.
-/

public section

namespace SSA.BaseInsertion

open Nom Ref SSA.Std BaseStructure

variable (N : Type) [DecidableEq N] [Infinite N]

/-- At the permissive exit, replacement and fresh-name cancellation
identify the closed trip with an immediate return. -/
theorem trip_eq :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (.arr .unit .top .one) (trip N) (.app .stoup .unit) .emp) :=
  Proofs.trip_eq

/-- The inserted label retains all three guarantees, including read-only behavior. -/
theorem inserted_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .part (boundary N) (inserted N) (boundary N)) :=
  Proofs.inserted_type

/-- The total label receiver avoids invariance on the active stoup. -/
theorem entry_type :
    Scoped (Weakening.specs N) (HeapTypicality.effects N) True
      (.lab .tot (boundary N) (entry N) (.arr loc .emp .one)) :=
  Proofs.entry_type

/-- The total region receiver also satisfies the local restriction. -/
theorem receiver_type :
    Scoped (Weakening.specs N) (HeapTypicality.effects N) True
      (.reg .tot (boundary N) (receiver N) .emp Fx.none) :=
  Proofs.receiver_type

/-- No effect works for the substituted label in either mode. -/
theorem no_label (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp φ)) :=
  Proofs.no_label m φ

/-- No effect works for the substituted region in either mode. -/
theorem no_region (m : Mode) (ε : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg m (boundary N) ((receiver N).ssubst (inserted N)) .emp ε) :=
  Proofs.no_region m ε

/-- Even the equation obtained by substituting in two reflexive equations fails. -/
theorem no_label_equation (u : RTm (model N) [] finish (.lab (.arr loc))) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (boundary N) ((entry N).ssubst (inserted N)) u (.arr loc .emp φ)) :=
  Proofs.no_label_equation u φ

/-- Any right-hand side is excluded at the stated heap contract. -/
theorem no_region_equation (s : RTm (model N) [] finish .reg) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg (boundary N) ((receiver N).ssubst (inserted N)) s .emp) :=
  Proofs.no_region_equation s

/-- Weakening the inserted label fails even if its output effect is forgotten. -/
theorem no_weakened (m : Mode) (φ : Fx) :
    ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab m (boundary N).wk ((inserted N).wk (A := loc)) (.arr .unit (small N) φ)) :=
  Proofs.no_weakened m φ

/-- Every proof of the closed inserted typing uses both replacement and invariance. -/
theorem needs_both :
    let j := Judg.lab (𝓔 := HeapTypicality.effects N) .part (boundary N) (inserted N) (boundary N)
    ¬ On (Weakening.specs N) (HeapTypicality.effects N) NoReplace j ∧
      ¬ On (Weakening.specs N) (HeapTypicality.effects N) Standard.NoInv j :=
  Proofs.needs_both

/-- The substituted label still has the claimed semantics on the actual machine. -/
theorem label_valid :
    ValidLab .part (boundary N) ((entry N).ssubst (inserted N)) (.arr loc .emp .one) := fun γ a => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletLab (inserted_type N) (.forgetLab (scoped_der (entry_type N)))) γ a

/-- The substituted region also has the claimed semantics. -/
theorem region_valid :
    ValidReg .part (boundary N) ((receiver N).ssubst (inserted N)) .emp .none := fun γ => by
  rw [RTm.den_ssubst]
  exact Weakening.sound (.sletReg (inserted_type N) (.forgetReg (scoped_der (receiver_type N)))) γ

end SSA.BaseInsertion
