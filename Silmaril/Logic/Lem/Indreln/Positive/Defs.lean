module

public import Silmaril.Logic.Lem.Indreln.Compile.Thms

/-! # Open rules for simultaneous monotone inductive relations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive

open Core Binders

variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}

/-- In both operands the candidate predicates are local variables.
The inputs are fixed across all rows and candidates. Only earlier
globals occur in the surrounding fragment. -/
structure Clause (F : Fragment) (σ : Signature n m) (inputs : Telescope n := ⟨0, Fin.elim0⟩) where
  locals : Telescope n
  premise : Term F (under (under (predicateTypes σ) inputs.types) locals.types) .bool
  head : Atom F σ (under (under (predicateTypes σ) inputs.types) locals.types)

/-- Use the existing compiler for finite premises, leaving the full
predicate telescope open. Rule labels remain with the original block. -/
def ofRule (r : Rule F σ) : Clause (Compile.language F) σ :=
  let ps := predicateTypes σ
  let v := inner ps r.locals.types
  ⟨r.locals, Compile.premise (outer ps r.locals.types) v r.premise,
    ⟨r.head.rel, fun j => Compile.expr v (r.head.args j)⟩⟩

variable {I : Telescope n} (M : Model F) (δ : TyEnv n) (ds : Env δ I.types) (rs : List (Clause F σ I))

def Clause.enabledAt (r : Clause F σ I) (X : Relations T σ δ) (ρ : Env δ r.locals.types) : Prop :=
  r.premise.eval M δ (extend (extend (characteristic X) ds) ρ) = true

noncomputable def Clause.resultAt (r : Clause F σ I) (X : Relations T σ δ)
    (ρ : Env δ r.locals.types) : Fact T σ δ :=
  r.head.fact M δ (extend (extend (characteristic X) ds) ρ)

/-- Each rule reads the same candidate at the same type assignment.
Even the arguments of a conclusion may depend on that candidate. -/
def consequencesAt (X : Relations T σ δ) : Relations T σ δ :=
  fun i => {xs | ∃ r ∈ rs, ∃ ρ, r.enabledAt M δ ds X ρ ∧ r.resultAt M δ ds X ρ = ⟨i, xs⟩}

def ClosedAt (X : Relations T σ δ) : Prop :=
  ∀ r ∈ rs, ∀ ρ, r.enabledAt M δ ds X ρ → (r.resultAt M δ ds X ρ).holds X

/-- Monotonicity concerns the entire operator, including the conclusions.
There is no continuity or finite-branching condition. -/
def denotesAt (mono : Monotone (consequencesAt M δ ds rs)) : Relations T σ δ :=
  OrderHom.lfp ⟨consequencesAt M δ ds rs, mono⟩

variable (rs : List (Clause F σ))

abbrev Clause.enabled (r : Clause F σ) := r.enabledAt M δ (fun i => i.elim0)

noncomputable abbrev Clause.result (r : Clause F σ) := r.resultAt M δ (fun i => i.elim0)

abbrev consequences := consequencesAt M δ (fun i => i.elim0) rs

abbrev Closed := ClosedAt M δ (fun i => i.elim0) rs

abbrev denotes := denotesAt M δ (fun i => i.elim0) rs

/-- The simultaneous predicate table for all ordinary type assignments. -/
noncomputable def model (M : Model F) (rs : List (Clause F σ))
    (h : ∀ δ, Monotone (consequences M δ rs)) : Model (declarations σ)
  | _, .rel i, δ => characteristic (denotes M δ rs (h δ)) i

end Silmaril.Logic.Lem.Indreln.Positive
