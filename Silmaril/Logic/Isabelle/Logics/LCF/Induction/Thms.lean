module

public import Silmaril.Logic.Isabelle.Logics.LCF.Induction.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Induction.Least

/-! # Deriving leastness using the LCF induction and admissibility schemas -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

variable {g a : Ty} {k m : ℕ}

/-- First-order substitution acts on the environment of a lowered term. -/
theorem subst_lowerTm (ρ : FOL.Term k) (t : Tm g a) (σ : Fin k → FOL.Term m) :
    (lowerTm t ρ).subst σ = lowerTm t (ρ.subst σ) :=
  Proofs.Logic.Isabelle.Logics.LCF.Induction.subst_lowerTm ρ t σ

variable (f : Tm g (.arr a a)) (z : Tm g a)

theorem least_prefixed (ρ : FOL.Term k) : At [] ρ (.imp (.less (.app f z) z) (.less (.fix f) z)) :=
  Proofs.Logic.Isabelle.Logics.LCF.Induction.least_prefixed ρ f z

theorem least_fixed (ρ : FOL.Term k) : At [] ρ (.imp (.eq (.app f z) z) (.less (.fix f) z)) :=
  Proofs.Logic.Isabelle.Logics.LCF.Induction.least_fixed ρ f z

/-- Isabelle2026 LCF.thy, least_FIX. This is a derivation with no external assumptions. -/
theorem derives_least_FIX : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (judgment (.imp (.eq (.app f z) z) (.less (.fix f) z)))) :=
  (Ground.derives_empty_iff system code _).mp (least_fixed f z (.var 0))

theorem derives_least_prefixed : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (judgment (.imp (.less (.app f z) z) (.less (.fix f) z)))) :=
  (Ground.derives_empty_iff system code _).mp (least_prefixed f z (.var 0))

/-- The fixed-point equation alone does not select a solution for the identity. -/
theorem derives_fix_identity : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (judgment (.eq (.fix (.lam .arg : Tm g (.arr a a))) .uu))) :=
  (Ground.derives_empty_iff system code _).mp
    (Proofs.Logic.Isabelle.Logics.LCF.Induction.fix_identity (.var 0))

end Silmaril.Logic.Isabelle.Logics.LCF
