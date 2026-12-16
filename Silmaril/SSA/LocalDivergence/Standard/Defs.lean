module

public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
public import Silmaril.SSA.LocalDivergence.Critical.Thms
public import Silmaril.SSA.RefinedConcurrent.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Labels.Thms

/-!
# Standard labels and the outcomes of ghost instructions

Neel Krishnaswami's *ssa-v2*, notes/concurrent/model.md §§5.2, 5.10–5.11.
See NOTICES/KrishnaswamiSSA. These tests are new.
-/

@[expose] public section
namespace SSA.LocalDivergence.Standard
open Nom Pool Ref SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Only inhale is tested. Outcomes include the enlarged heap and are
quotiented by renaming bound names. -/
def FiniteInhale (w : Heap A) : (model A).sig.Act → Prop
  | ⟨.inr (.inhale _), f⟩ => (inhaleSet f w).Finite
  | _ => True

/-- A condition on individual instructions, including those inside a fork.
Structural pool operations need no additional test. -/
def Allowed : (thrSigF A (Fml A) (model A).sig).Act → Prop
  | ⟨.inl k, v⟩ => ∀ w, FiniteInhale w ⟨k, v⟩
  | _ => True

variable {Γ : Ctx sig} {l : sig.LTy} {P : sig.CTy}

/-- A syntactic test on each inhale annotation, including inside a child
and beneath a binder. Both its reply and its resource count. -/
def FiniteGhosts (t : CTm (thr A) Γ l P) : Prop :=
  RefinedConcurrent.EveryInhale (fun U => ∀ γ w, (inhaleSet (U.fam γ) w).Finite) t

variable (A) in
/-- Return the result of `inhale (x : Val. emp)`, ignoring the unit input. -/
noncomputable def arbitraryValue :
    CTm (thr A) [] (.arr (.base SBase.val)) (.lab (.arr .unit)) :=
  .lam (.inhale (.base SBase.val) .emp (.app .stoup (.var .z)))

end SSA.LocalDivergence.Standard
