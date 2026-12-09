module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
public import Silmaril.Formats.Tokenization.Bitstream.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Tokenization

public section
namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization
open Silmaril.Formats.Tokenization.Bitstream

/-- This consumer is tied to the actual parser, for every term and every suffix. -/
theorem consume_eq_some_iff {term : Term} {input rest : Bits} :
    consume term input = some rest ↔ input = encode term ++ rest :=
  Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Tokenization.consume_eq_some_iff

theorem consume_exact {term : Term} {input rest : Bits} :
    consume term input = some rest ↔ Postfix (graph encode term) input rest := by
  simp [consume_eq_some_iff, Postfix, graph]

theorem consume_sound : Sound (graph encode) consume :=
  fun ⦃_ _ _⦄ h => consume_exact.mp h

theorem consume_complete : Complete (graph encode) consume :=
  fun ⦃_ _ _⦄ h => consume_exact.mpr h

theorem consume_count {term : Term} {input rest : Bits} (h : consume term input = some rest) :
    Count (graph encode term) input (input.length - rest.length) ∧
      input.drop (input.length - rest.length) = rest :=
  postfix_iff_count.mp (consume_exact.mp h)

/-- The existing exact BLC decoder uses precisely the generic empty-suffix rule. -/
theorem finish_parsePrefix (input : Bits) : finish parsePrefix input = decode input := by
  apply Option.ext
  intro term
  simp only [finish_eq_some_iff, parsePrefix_eq_some_iff, decode_eq_some_iff, List.append_nil]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization
