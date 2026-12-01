module

public import Silmaril.Formats.Tokenization.Thms
public import Silmaril.Prelude.Tokens.Like

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u v

variable {Seq : Type u} {Token : Type v} [TokenListLike Seq Token]

/-- The byte spellings of a representation's projected tokens, concatenated in projection order. -/
def denote (R : Family Token) : Family Seq :=
  fun value => lift R (TokenListLike.toTokenList value)

variable {R S : Family Token}

/-- Pointwise inclusion of token spellings passes to projected representations. -/
theorem denote_mono (h : Refines R S) : Refines (denote (Seq := Seq) R) (denote S) := by
  intro _ _ hbytes
  exact lift_mono h hbytes

/-- A literal encoder sound for each token is sound after projection and concatenation. -/
theorem denote_encodeList_sound {encode : Token → Bytes} (h : Refines (graph encode) R) :
    Refines (graph (fun value : Seq => encodeList encode (TokenListLike.toTokenList value)))
      (denote R) := by
  intro _ _ hbytes
  exact encodeList_sound h hbytes

/-- When the whole projects to the appended token lists, its spellings split in the same order. -/
theorem denote_append {whole left right : Seq} {bytes : Bytes}
    (h : TokenListLike.toTokenList whole =
      TokenListLike.toTokenList left ++ TokenListLike.toTokenList right) :
    denote R whole bytes ↔
      ∃ l r, denote R left l ∧ denote R right r ∧ bytes = l ++ r := by
  rw [denote, h]
  exact lift_append

end Silmaril.Formats.Tokenization
