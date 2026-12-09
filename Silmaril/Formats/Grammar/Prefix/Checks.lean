module

import Silmaril.Formats.Grammar.Defs
import Silmaril.Formats.Grammar.Prefix.Thms
meta import Silmaril.Formats.Grammar.Prefix.Defs
meta import Silmaril.Formats.Tokenization.Monadic

namespace Silmaril.Formats.Grammar.Prefix

/-- A literal header, a separator, a nonzero byte and two payload bytes. -/
private def packet : Parser Tokenization.Bytes :=
  bind (orElse (literal [97, 98]) (fun () => literal [97])) fun _ =>
    bind (oneOf [58, 61]) fun _ =>
      bind (noneOf [0]) fun _ => take 2

private def packetSpec : Spec Tokenization.Bytes :=
  Spec.bind (Spec.orElse (Spec.literal [97, 98]) (Spec.literal [97])) fun _ =>
    Spec.bind (Spec.satisfy fun b => b ∈ ([58, 61] : Tokenization.Bytes)) fun _ =>
      Spec.bind (Spec.satisfy fun b => b ∉ ([0] : Tokenization.Bytes)) fun _ => Spec.take 2

private theorem packet_models : Models packet packetSpec :=
  bind_models (orElse_models (q := fun () => literal [97]) (literal_models _) (literal_models _)) fun _ =>
    bind_models (oneOf_models _) fun _ =>
      bind_models (noneOf_models _) fun _ => take_models _

example (input : Tokenization.Bytes) (result : Observation Tokenization.Bytes) :
    observe packet input = some result ↔ packetSpec input result.value result.rest ∧
      ∃ consumed, input = consumed ++ result.rest ∧ result.stop = consumed.length :=
  observe_iff packet_models input result

#guard observe packet [97, 58, 1, 2, 3, 0] = some ⟨[2, 3], 5, [0]⟩
#guard observe packet [97, 98, 61, 1, 2, 3, 0] = some ⟨[2, 3], 6, [0]⟩
#guard observe packet [97, 58, 0, 2, 3] = none
#guard observe packet [97, 58, 1, 2] = none

#guard observe (literal []) [7] = some ⟨[], 0, [7]⟩
#guard observe (take 0) [] = some ⟨[], 0, []⟩
#guard oneOf [] [7] = none
#guard noneOf [] [] = none
#guard observe (many (oneOf [97])) [97, 97, 98] = some ⟨[97, 97], 2, [98]⟩
#guard many (literal []) [97] = none
#guard many (orElse (literal [97]) (fun () => literal [])) [97] = none
#guard observe (fun _ => some ((), [9])) [7, 8] = none
#guard observe (fun _ => some ((), [7, 8])) [7] = none

-- A failed sequence gives the right branch the original input.
#guard observe (orElse (bind (literal [97]) (fun _ => literal [98]))
    (fun () => literal [97])) [97, 99] = some ⟨[97], 1, [99]⟩

-- Ordered choice keeps the short left success and its remainder.
private def chooseHeader : Parser Tokenization.Bytes :=
  orElse (literal [97]) (fun () => literal [97, 98])

#guard observe chooseHeader [97, 98, 99] = some ⟨[97], 1, [98, 99]⟩
#guard bind chooseHeader (fun _ => literal [99]) [97, 98, 99] = none

-- In the list-valued parser both choices survive, including the longer match.
private def allHeaders : Tokenization.Parser Tokenization.Bytes :=
  Tokenization.Parser.orElse (Tokenization.Parser.literal [97])
    (fun () => Tokenization.Parser.literal [97, 98])

#guard Tokenization.Parser.bind allHeaders (fun _ => Tokenization.Parser.literal [99])
    [97, 98, 99] = [([99], [])]

-- EBNF also admits the longer derivation when followed by the continuation.
example : Ebnf.Derives (fun _ : Unit => .empty)
    (.sequence (.alternative (.terminal 97) (.sequence (.terminal 97) (.terminal 98)))
      (.terminal 99)) ([97, 98, 99] : Tokenization.Bytes) :=
  .sequence (.right (.sequence (.terminal 97) (.terminal 98))) (.terminal 99)

end Silmaril.Formats.Grammar.Prefix
