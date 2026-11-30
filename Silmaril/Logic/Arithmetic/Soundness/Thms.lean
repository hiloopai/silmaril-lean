module

public import Silmaril.Logic.Arithmetic.Soundness.Defs
public import Silmaril.Logic.Arithmetic.Peano
import Silmaril.Proofs.Logic.Arithmetic.Soundness.Basic
import Silmaril.Proofs.Logic.Arithmetic.Soundness.Bounded

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Soundness

open Hierarchy

variable {Ax : AxiomFamily}

theorem standardSound_of_validStandard (h : ValidStandard Ax) : StandardSound Ax :=
  Proofs.Logic.Arithmetic.Soundness.standardSound_of_validStandard h

theorem StandardSound.sigmaSound (h : StandardSound Ax) (level : ℕ) : SigmaSound Ax level :=
  fun φ _ hφ => h φ hφ

theorem StandardSound.piSound (h : StandardSound Ax) (level : ℕ) : PiSound Ax level :=
  fun φ _ hφ => h φ hφ

theorem StandardSound.omegaConsistent (h : StandardSound Ax) : OmegaConsistent Ax :=
  Proofs.Logic.Arithmetic.Soundness.omegaConsistent_of_standardSound h

theorem OmegaConsistent.consistent (h : OmegaConsistent Ax) : Consistent Ax :=
  Proofs.Logic.Arithmetic.Soundness.consistent_of_omegaConsistent h

theorem OmegaConsistent.true_ex (h : OmegaConsistent Ax) {p : Formula 1}
    (hr : NumeralRefutable Ax p) (hp : Provable Ax (.ex p)) : TrueInNat (.ex p) :=
  Proofs.Logic.Arithmetic.Soundness.omegaConsistent_true_ex h hr hp

theorem OmegaConsistent.sigma1Sound (h : OmegaConsistent Ax)
    (hn : Sigma1Presentable Ax) : Sigma1Sound Ax :=
  Proofs.Logic.Arithmetic.Soundness.sigma1Sound_of_omegaConsistent h hn

/-- Robinson Q refutes every false numeral instance of a bounded formula,
including bounded quantifiers and the definitionally expanded order relation. -/
theorem q_bounded_numeralRefutable (p : BoundedFormula 1) :
    NumeralRefutable QAxiom p.toFormula :=
  Proofs.Logic.Arithmetic.Soundness.bounded_numeralRefutable p

theorem ExtendsQ.bounded_numeralRefutable (hQ : ExtendsQ Ax) (p : BoundedFormula 1) :
    NumeralRefutable Ax p.toFormula :=
  Proofs.Logic.Arithmetic.Soundness.numeralRefutable_of_extendsQ hQ p

theorem OmegaConsistent.true_bounded_ex (h : OmegaConsistent Ax) (hQ : ExtendsQ Ax)
    {p : BoundedFormula 1} (hp : Provable Ax (.ex p.toFormula)) :
    TrueInNat (.ex p.toFormula) :=
  h.true_ex (hQ.bounded_numeralRefutable p) hp

theorem OmegaConsistent.sigma1Sound_of_extendsQ (h : OmegaConsistent Ax)
    (hQ : ExtendsQ Ax) (hn : BoundedSigma1Normalizes Ax) : Sigma1Sound Ax :=
  h.sigma1Sound (Proofs.Logic.Arithmetic.Soundness.boundedSigma1_presentable hQ hn)

theorem q_extendsQ : ExtendsQ QAxiom := fun {_ _} a => ⟨.ax a⟩

theorem pa_extendsQ : ExtendsQ PAAxiom := fun {_ _} a => ⟨qToPA (.ax a)⟩

theorem q_standardSound : StandardSound QAxiom :=
  standardSound_of_validStandard (@qAxiomSound)

theorem pa_standardSound : StandardSound PAAxiom :=
  standardSound_of_validStandard (@paAxiomSound)

theorem q_omegaConsistent : OmegaConsistent QAxiom := q_standardSound.omegaConsistent

theorem pa_omegaConsistent : OmegaConsistent PAAxiom := pa_standardSound.omegaConsistent

end Silmaril.Logic.Arithmetic.Soundness
