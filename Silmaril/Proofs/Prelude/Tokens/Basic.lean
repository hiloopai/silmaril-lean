module

public import Silmaril.Prelude.Tokens.Defs
import Init.Data.List.Lemmas

public section
namespace Silmaril.Proofs.Prelude.Tokens

open Silmaril.ChunkSeq.Balanced

universe u
variable {τ : Type u}

private theorem toList_foldl_push (tokens : KTokens τ) (items : List τ) :
    (items.foldl KTokens.push tokens).toList = tokens.toList ++ items := by
  induction items generalizing tokens with
  | nil => simp
  | cons item items ih =>
    have step : (tokens.push item).toList = tokens.toList ++ [item] :=
      Seq.toList_insert tokens item
    simp only [List.foldl_cons, ih, step, List.append_assoc, List.singleton_append]

theorem toList_append (left right : KTokens τ) : (left ++ right).toList = left.toList ++ right.toList :=
  toList_foldl_push left right.toList

end Silmaril.Proofs.Prelude.Tokens
