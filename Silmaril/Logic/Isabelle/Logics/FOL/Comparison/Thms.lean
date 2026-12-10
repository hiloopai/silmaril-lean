module

public import Silmaril.Logic.Isabelle.Logics.FOL.Comparison.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Comparison.Basic

/-! # A conservative embedding of ordinary first-order natural deduction -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples Silmaril.Consequence.FirstOrder
universe u
variable {k m : ℕ}

theorem ofUFOL_subst (σ : Fin k → Term m) (P : UFOL.Formula signature k) :
    Formula.ofUFOL (P.subst σ) = (Formula.ofUFOL P).subst σ :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.ofUFOL_subst σ P

theorem toUFOL_subst (σ : Fin k → Term m) (P : Formula k) :
    (P.subst σ).toUFOL = P.toUFOL.subst σ :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.toUFOL_subst σ P

theorem to_ofUFOL (P : UFOL.Formula signature k) : (Formula.ofUFOL P).toUFOL = P :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.to_ofUFOL P

theorem seq_to_ofUFOL (j : ND.Seq signature) : (Seq.ofUFOL j).toUFOL = j :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.seq_to_ofUFOL j

theorem ofUFOL_derives {Γ j} (d : nd.derives Γ j) :
    system.derives (Γ.map Seq.ofUFOL) (Seq.ofUFOL j) :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.ofUFOL_derives d

theorem toUFOL_derives {Γ j} (d : system.derives Γ j) :
    nd.derives (Γ.map Seq.toUFOL) j.toUFOL :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.toUFOL_derives d

theorem derives_ofUFOL_iff (Γ : List (ND.Seq signature)) (j : ND.Seq signature) :
    system.derives (Γ.map Seq.ofUFOL) (Seq.ofUFOL j) ↔ nd.derives Γ j :=
  Proofs.Logic.Isabelle.Logics.FOL.Comparison.derives_ofUFOL_iff Γ j

theorem ofUFOL_injective : Function.Injective (@Formula.ofUFOL k) :=
  Function.LeftInverse.injective to_ofUFOL

/-- Exact Pure proof equivalence for every ordinary first-order judgment. -/
theorem nd_pure_iff (Γ : List (ND.Seq signature)) (j : ND.Seq signature) :
    nd.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (sentence '' {p | p ∈ Γ.map Seq.ofUFOL}) (sentence (Seq.ofUFOL j)) :=
  (derives_ofUFOL_iff Γ j).symm.trans (derives_iff _ _)

theorem sat_expand_nd (N : UFOL.Structure signature) (j : ND.Seq signature) :
    ((Isabelle.rooms.{u} axioms).obj Ground.signature).Sat (expandUFOL N) (sentence (Seq.ofUFOL j)) ↔
      j.ValidIn N := by rw [sat_expandUFOL, seq_to_ofUFOL]

end Silmaril.Logic.Isabelle.Logics.FOL
