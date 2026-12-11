module

public import Silmaril.Logic.Isabelle.Logics.LCF.Defs
public import Silmaril.Logic.Isabelle.Logics.Computational.Deduction

/-! # Typed object judgments for Scott induction in Isabelle/LCF -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open Computational

variable {g a : Ty} {k : ℕ}

/-- Derivation with local hypotheses in the shared first-order context. -/
abbrev At (Γ : List (FOL.Formula k)) (ρ : FOL.Term k) (p : Form g) :=
  Deduces Extra Γ (lower p ρ)

theorem Law.atEnv {Γ : List (FOL.Formula k)} {p : Form g} (h : Law p) (ρ : FOL.Term k) :
    At Γ ρ p := fact (.law h ρ)

/-- Use the conditional predicate so the induction step can be generalized
in the empty local context. The upper bound is independent of the bound variable. -/
def boundedBy (f : Tm g (.arr a a)) (z : Tm g a) : Form (.prod g a) :=
  .imp (.less (Tm.app f z).up z.up) (.less .arg z.up)

end Silmaril.Logic.Isabelle.Logics.LCF
