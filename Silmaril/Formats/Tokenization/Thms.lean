module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Formats.Tokenization.Partial
public import Silmaril.Formats.Tokenization.Total
import Silmaril.Proofs.Formats.Tokenization.Denotation
import Silmaril.Proofs.Formats.Tokenization.Consumption

public section

namespace Silmaril.Formats.Tokenization

universe u

variable {Token : Type u} {R S T : Family Token}

theorem refines_refl : Refines R R :=
  Proofs.Formats.Tokenization.refines_refl

theorem refines_trans (hRS : Refines R S) (hST : Refines S T) : Refines R T :=
  Proofs.Formats.Tokenization.refines_trans hRS hST

theorem refines_antisymm (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  Proofs.Formats.Tokenization.refines_antisymm hRS hSR

/-- Pointwise intersection is the greatest lower bound for refinement. -/
theorem refines_meet_iff : Refines T (meet R S) ↔ Refines T R ∧ Refines T S :=
  Proofs.Formats.Tokenization.refines_meet_iff

/-- Pointwise union is the least upper bound for refinement. -/
theorem join_refines_iff : Refines (join R S) T ↔ Refines R T ∧ Refines S T :=
  Proofs.Formats.Tokenization.join_refines_iff

@[simp] theorem lift_nil {bytes : Bytes} : lift R [] bytes ↔ bytes = [] :=
  Proofs.Formats.Tokenization.lift_nil

@[simp] theorem lift_singleton {token : Token} {bytes : Bytes} :
    lift R [token] bytes ↔ R token bytes :=
  Proofs.Formats.Tokenization.lift_singleton

theorem lift_mono (hRS : Refines R S) : Refines (lift R) (lift S) :=
  Proofs.Formats.Tokenization.lift_mono hRS

/-- A spelling of a concatenated token list splits into two corresponding byte strings. -/
theorem lift_append {left right : List Token} {bytes : Bytes} :
    lift R (left ++ right) bytes ↔
      ∃ l r, lift R left l ∧ lift R right r ∧ bytes = l ++ r :=
  Proofs.Formats.Tokenization.lift_append

/-- A common token-by-token split gives a spelling in both lifted families. -/
theorem lift_meet_refines : Refines (lift (meet R S)) (meet (lift R) (lift S)) :=
  Proofs.Formats.Tokenization.lift_meet_refines

/-- Lifting the pointwise join permits a separate choice of family at each token. -/
theorem join_refines_lift : Refines (join (lift R) (lift S)) (lift (join R S)) :=
  Proofs.Formats.Tokenization.join_refines_lift

theorem lift_graph (encode : Token → Bytes) :
    lift (graph encode) = graph (encodeList encode) :=
  Proofs.Formats.Tokenization.lift_graph encode

theorem encodeList_sound {encode : Token → Bytes} (h : Refines (graph encode) R) :
    Refines (graph (encodeList encode)) (lift R) :=
  Proofs.Formats.Tokenization.encodeList_sound h

theorem encodeList_complete {encode : Token → Bytes} (h : Refines R (graph encode)) :
    Refines (lift R) (graph (encodeList encode)) :=
  Proofs.Formats.Tokenization.encodeList_complete h

theorem lift_hasSpelling (h : HasSpelling R) : HasSpelling (lift R) :=
  Proofs.Formats.Tokenization.lift_hasSpelling h

theorem hasSpelling_iff_lift : HasSpelling R ↔ HasSpelling (lift R) :=
  Proofs.Formats.Tokenization.hasSpelling_iff_lift

theorem hasSpelling_of_encoder {encode : Token → Bytes} (h : Refines (graph encode) R) :
    HasSpelling R :=
  Proofs.Formats.Tokenization.hasSpelling_of_encoder h

theorem lift_ne_nil (h : Positive R) {tokens : List Token} {bytes : Bytes}
    (hne : tokens ≠ []) (hb : lift R tokens bytes) : bytes ≠ [] :=
  Proofs.Formats.Tokenization.lift_ne_nil h hne hb

/-- Two lifts can admit the same bytes using different token boundaries. -/
theorem lift_meet_counterexample :
    ∃ (R S : Family Bool) (tokens : List Bool) (bytes : Bytes),
      meet (lift R) (lift S) tokens bytes ∧ ¬ lift (meet R S) tokens bytes :=
  Proofs.Formats.Tokenization.lift_meet_counterexample

/-- A spelling formed by mixing families may belong to neither lift. -/
theorem lift_join_counterexample :
    ∃ (R S : Family Bool) (tokens : List Bool) (bytes : Bytes),
      lift (join R S) tokens bytes ∧ ¬ join (lift R) (lift S) tokens bytes :=
  Proofs.Formats.Tokenization.lift_join_counterexample

variable {P : Bytes → Prop} {input rest spelling : Bytes} {n : Nat}

/-- The postfix determines the consumed count by the difference in lengths. -/
theorem postfix_iff_count :
    Postfix P input rest ↔
      Count P input (input.length - rest.length) ∧
        input.drop (input.length - rest.length) = rest :=
  Proofs.Formats.Tokenization.postfix_iff_count

/-- The consumed prefix is recovered by taking its count from the input. -/
theorem consumedPrefix_iff_count :
    ConsumedPrefix P input spelling ↔
      Count P input spelling.length ∧ input.take spelling.length = spelling :=
  Proofs.Formats.Tokenization.consumedPrefix_iff_count

/-- An in-bounds count determines the postfix by dropping that many bytes. -/
theorem count_iff_postfix (h : n ≤ input.length) :
    Count P input n ↔ Postfix P input (input.drop n) :=
  Proofs.Formats.Tokenization.count_iff_postfix h

theorem postfix_length_lt (hpos : ¬ P []) (h : Postfix P input rest) :
    rest.length < input.length :=
  Proofs.Formats.Tokenization.postfix_length_lt hpos h

theorem postfix_lift_nil : Postfix (lift R []) input rest ↔ input = rest :=
  Proofs.Formats.Tokenization.postfix_lift_nil

/-- Relational consumption of a token concatenation composes through an intermediate postfix. -/
theorem postfix_lift_append {left right : List Token} :
    Postfix (lift R (left ++ right)) input rest ↔
      ∃ middle, Postfix (lift R left) input middle ∧
        Postfix (lift R right) middle rest :=
  Proofs.Formats.Tokenization.postfix_lift_append

theorem postfix_lift_cons {token : Token} {tokens : List Token} :
    Postfix (lift R (token :: tokens)) input rest ↔
      ∃ middle, Postfix (R token) input middle ∧ Postfix (lift R tokens) middle rest :=
  Proofs.Formats.Tokenization.postfix_lift_cons

/-- Coherence is exactly prefix-freeness among the spellings of each fixed token. -/
theorem prefixCoherent_iff :
    PrefixCoherent R ↔
      ∀ ⦃token left right⦄, R token left → R token right → left <+: right → left = right :=
  Proofs.Formats.Tokenization.prefixCoherent_iff

theorem graph_prefixCoherent (encode : Token → Bytes) : PrefixCoherent (graph encode) :=
  Proofs.Formats.Tokenization.graph_prefixCoherent encode

theorem lift_prefixCoherent (h : PrefixCoherent R) : PrefixCoherent (lift R) :=
  Proofs.Formats.Tokenization.lift_prefixCoherent h

/-- An Option-valued consumer can be complete only for a prefix-coherent family. -/
theorem prefixCoherent_of_complete {consume : Token → Bytes → Option Bytes}
    (h : Complete R consume) : PrefixCoherent R :=
  Proofs.Formats.Tokenization.prefixCoherent_of_complete h

@[simp] theorem consumeLiteral_eq_some {literal : Bytes} :
    consumeLiteral literal input = some rest ↔ input = literal ++ rest :=
  Proofs.Formats.Tokenization.consumeLiteral_eq_some

theorem consumeLiteral_exact (encode : Token → Bytes) (token : Token) :
    consumeLiteral (encode token) input = some rest ↔ Postfix (graph encode token) input rest :=
  Proofs.Formats.Tokenization.consumeLiteral_exact encode token

variable {consume : Token → Bytes → Option Bytes}

theorem consumeList_append (left right : List Token) :
    consumeList consume (left ++ right) input =
      (consumeList consume left input).bind (consumeList consume right) :=
  Proofs.Formats.Tokenization.consumeList_append left right

theorem consumeList_sound (h : Sound R consume) : Sound (lift R) (consumeList consume) :=
  Proofs.Formats.Tokenization.consumeList_sound h

theorem consumeList_complete (h : Complete R consume) :
    Complete (lift R) (consumeList consume) :=
  Proofs.Formats.Tokenization.consumeList_complete h

theorem consumeList_exact (hs : Sound R consume) (hc : Complete R consume)
    {tokens : List Token} :
    consumeList consume tokens input = some rest ↔ Postfix (lift R tokens) input rest :=
  Proofs.Formats.Tokenization.consumeList_exact hs hc

/-- Sequential literal consumption agrees with consuming the concatenated literal. -/
theorem consumeList_literals (encode : Token → Bytes) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input =
      consumeLiteral (encodeList encode tokens) input :=
  Proofs.Formats.Tokenization.consumeList_literals encode tokens

theorem consumeList_progress (hs : Sound R consume) (hp : Positive R) {tokens : List Token}
    (hne : tokens ≠ []) (h : consumeList consume tokens input = some rest) :
    rest.length < input.length :=
  Proofs.Formats.Tokenization.consumeList_progress hs hp hne h

end Silmaril.Formats.Tokenization
