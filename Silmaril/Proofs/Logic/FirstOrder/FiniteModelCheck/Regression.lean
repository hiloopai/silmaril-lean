module

import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs
import Mathlib.ModelTheory.Syntax
meta import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs
meta import Mathlib.ModelTheory.Syntax

namespace Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck

open Silmaril.Logic.FirstOrder.FiniteModelCheck

private abbrev emptySignature : Signature := ⟨0, Fin.elim0⟩

#guard (interpretations emptySignature 0).length == 1
#guard (interpretations emptySignature 3).length == 1
#guard spectrumDecide (σ := emptySignature) ⊤ 3

private abbrev signature : Signature := ⟨4, ![0, 0, 1, 2]⟩

private def nullary : signature.language.Relations 0 := ⟨0, rfl⟩
private def otherNullary : signature.language.Relations 0 := ⟨1, rfl⟩
private def unary : signature.language.Relations 1 := ⟨2, rfl⟩
private def binary : signature.language.Relations 2 := ⟨3, rfl⟩

private def flag : signature.language.Sentence := .rel nullary Fin.elim0
private def otherFlag : signature.language.Sentence := .rel otherNullary Fin.elim0

-- Only the first nullary flag, the unary tuple (1), and the binary tuple (0, 1) are true.
private def table : Interpretation signature 2 := interpretationOfCode signature 2 73

#guard positionCount signature 0 == 2
#guard positionCount signature 2 == 8
#guard (interpretations signature 0).length == 4
#guard (interpretations signature 2).length == 256
#guard evalSentence table flag
#guard !evalSentence table otherFlag
#guard (eval table (fun _ : Unit => 1) (.rel unary ![.var (.inl ())]) Fin.elim0)
#guard (eval table (fun _ : Unit => 1)
  (.rel binary ![.var (.inr 0), .var (.inl ())]) (fun _ : Fin 1 => 0))
#guard !(eval table (fun _ : Unit => 1)
  (.rel binary ![.var (.inl ()), .var (.inr 0)]) (fun _ : Fin 1 => 0))

-- Universal quantification is vacuous on the empty carrier, but the spectrum excludes size zero.
private def atMostOne : signature.language.Sentence :=
  .all (.all (.equal (.var (.inr 0)) (.var (.inr 1))))

#guard evalSentence (interpretationOfCode signature 0 0) atMostOne
#guard evalSentence (interpretationOfCode signature 0 1) flag
#guard !spectrumDecide atMostOne 0
#guard spectrumDecide (flag ⊓ otherFlag.not ⊓ atMostOne) 1
#guard !spectrumDecide atMostOne 2
#guard spectrumDecide (σ := signature) (.ex (.rel unary ![.var (.inr 0)])) 2
#guard !spectrumDecide (flag ⊓ flag.not) 1

end Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck
