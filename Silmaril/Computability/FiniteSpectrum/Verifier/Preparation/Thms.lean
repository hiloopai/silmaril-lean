module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Layout
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Scans

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier

/-- The counted size scan implements canonical positive binary decoding. -/
theorem parseSize_value (input : List Bool) :
    (parseSize input).value = CertificateBounds.decodeSize input :=
  Proofs.parseSize_value input

/-- The counted layout pass computes the exact number of table bits. -/
theorem tableSize_value (σ : Logic.FirstOrder.FiniteModelCheck.Signature) (n : Nat) :
    (blockSum n (arities σ)).value = Logic.FirstOrder.FiniteModelCheck.positionCount σ n :=
  Proofs.tableSize_value σ n

end Silmaril.Computability.FiniteSpectrum.Verifier
