module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Proof

/-! # Ranked soundness of the exact typed uniformity rule -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

/-- The exact uniformity endpoints are related at every typed environment
by the ranked induction hypothesis on the constructor's actual square.
The pure map returns the same value in the seed, continue arm, and
substitution images. -/
theorem iterUniformity_mutuallySimulates
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (hp : Parallel.Pure (⊥ : Bool) h)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (square : LoweringCongruent (LetParIter.Typing.uniformityLeft db dh)
      (LetParIter.Typing.uniformityRight db' dh)) :
    LoweringCongruent (.iter (h := rfl) da db) (.iter (h := rfl) (.let₁ da dh) db') :=
  fun γ ρ =>
    Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.iterUniformity_mutuallySimulates
      da dh hp db db' γ ρ (fun x => square γ (ρ, x))

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
