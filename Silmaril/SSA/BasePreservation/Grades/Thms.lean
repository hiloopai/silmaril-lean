module

public import Silmaril.SSA.BaseStructure.Standard.Thms
import Silmaril.Proofs.SSA.BasePreservation.Grades.Choice

/-! S2 with imprecise allocation. New proofs for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation.Grades

open Nom Ref BaseStructure BaseStructure.Weakening

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx Std.sig}
  {l : Std.sig.LTy} {m : Mode} {L : LTyR (Std.model N) Γ l}
  {P : Assn (Std.model N) Γ} {r : RTm (Std.model N) Γ l .reg} {ε : Fx}

/-- With any contracts, the effect can be forgotten before adding a name.
Keep the original stoup, precondition and mode. -/
theorem loose_wk {Sg : Specs (Std.model N)}
    (h : On Sg (HeapTypicality.effects N) Standard.NoInv (.reg m L r P ε)) (B : Std.sig.Ty) :
    Der Sg (HeapTypicality.effects N) (wk B (.reg m L r P Fx.none)) :=
  toDer (weaken (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun he => he rfl) (Standard.loose_reg h) B)

/-- Uncertainty about the contents still permits reading and freeing the allocated cell. -/
theorem scheduler_total (N : Type) [DecidableEq N] [Infinite N] :
    On (Weakening.specs N) (HeapTypicality.effects N) NoReplace (regionTyping N .tot Fx.nbOnly) :=
  Proofs.scheduler_total N

/-- The region and label of the determinism counterexample both keep totality and
nonblocking after any one-variable extension. Compare `Weakening.no_region_det`
and `Weakening.no_label_det` for the extension by a location. -/
theorem scheduler_wk (N : Type) [DecidableEq N] [Infinite N] (B : Std.sig.Ty) :
    Der (Weakening.specs N) (HeapTypicality.effects N) (wk B (regionTyping N .tot Fx.nbOnly)) ∧
    Der (Weakening.specs N) (HeapTypicality.effects N) (wk B (labelTyping N .tot Fx.nbOnly)) :=
  Proofs.scheduler_wk N B

end SSA.BasePreservation.Grades
