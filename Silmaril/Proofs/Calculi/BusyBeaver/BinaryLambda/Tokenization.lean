module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms

public section
namespace Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Tokenization
open Silmaril.Calculi.BusyBeaver.BinaryLambda
open Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization
open Silmaril.Formats.Tokenization.Bitstream

theorem consume_eq_some_iff {term : Term} {input rest : Bits} :
    consume term input = some rest ↔ input = encode term ++ rest := by
  simp only [consume, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨parsed, tail, hp, hs⟩
    split at hs
    · next he =>
      subst parsed
      obtain rfl := Option.some.inj hs
      exact parsePrefix_eq_some_iff.mp hp
    · contradiction
  · intro h
    exact ⟨term, rest, parsePrefix_eq_some_iff.mpr h, by simp⟩

end Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Tokenization
