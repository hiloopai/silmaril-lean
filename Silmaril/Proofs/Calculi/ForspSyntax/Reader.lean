module

public import Silmaril.Calculi.ForspSyntax.Reader

/-! # Round trips through the character scanner and list parser -/

namespace Silmaril.Calculi.ForspSyntax.Proofs

private theorem nest_tokens (xs : Forms) (outer : List Forms) :
    xs.tokens.foldr nest (.ok (.nil, outer)) = .ok (xs, outer) := by
  induction xs generalizing outer with
  | nil => rfl
  | leaf a xs ih => simp [Forms.tokens, ih, nest]
  | list xs ys hx hy => simp [Forms.tokens, List.foldr_append, hx, hy, nest]

public theorem parseTokens_tokens (xs : Forms) : parseTokens xs.tokens = .ok xs := by
  simp [parseTokens, nest_tokens]

private def suffix (xs : Forms) (outer : List Forms) : List Token :=
  xs.tokens ++ outer.flatMap (fun ys => .right :: ys.tokens)

private theorem nest_suffix (ts : List Token) (xs : Forms) (outer : List Forms)
    (h : ts.foldr nest (.ok (.nil, [])) = .ok (xs, outer)) : suffix xs outer = ts := by
  induction ts generalizing xs outer with
  | nil => cases h; rfl
  | cons t ts ih =>
    rw [List.foldr_cons] at h
    cases e : ts.foldr nest (.ok (.nil, [])) with
    | error err => simp [e, nest] at h
    | ok st =>
      obtain ⟨ys, more⟩ := st
      rw [e] at h
      rw [← ih ys more e]
      cases t with
      | leaf a => cases h; rfl
      | right => cases h; rfl
      | left =>
        cases more with
        | nil => cases h
        | cons zs rest => cases h; simp [suffix, Forms.tokens, List.append_assoc]

public theorem tokens_of_parseTokens (ts : List Token) (xs : Forms)
    (h : parseTokens ts = .ok xs) : xs.tokens = ts := by
  unfold parseTokens at h
  split at h <;> cases h
  rename_i e
  simpa [suffix] using nest_suffix ts xs [] e

open Lexer

private theorem scan_scalar (r : Reader) (cs : List Char) (k : Prefix) (acc : List Char)
    (ts : List Token) (h : ∀ c ∈ cs, classify r c = .ordinary) :
    cs.foldl (step r) (.scalar k acc ts) = .scalar k (cs.reverse ++ acc) ts := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at h
    simp [step, h.1, ih _ h.2, List.append_assoc]

private theorem scan_string (r : Reader) (cs acc : List Char) (ts : List Token)
    (h : ∀ c ∈ cs, c ≠ '"' ∧ c ≠ '\x00') :
    cs.foldl (step r) (.string acc ts) = .string (cs.reverse ++ acc) ts := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at h
    simp [step, h.1.1, h.1.2, ih _ h.2, List.append_assoc]

private theorem scan_token (r : Reader) (t : Token) (ts : List Token)
    (h : t.Printable r) :
    (t.chars ++ [' ']).foldl (step r) (gap ts) = gap (t :: ts) := by
  cases t with
  | left | right => rfl
  | leaf a =>
    cases a with
    | tick =>
      simp only [Token.Printable] at h
      simp [Token.chars, gap, step, classify, h, flush]
    | scalar k s =>
      simp only [Token.Printable] at h
      cases k <;> simp at h
      all_goals simp [Token.chars, Prefix.chars, gap, List.foldl_append, step, classify,
        flush, h.1, scan_scalar r s.toList _ _ _ h.2]
    | string s =>
      simp only [Token.Printable] at h
      simp [Token.chars, List.foldl_append, step, classify, h.1, gap, flush,
        scan_string r s.toList _ _ h.2]

private theorem scan_tokens (r : Reader) (ts acc : List Token)
    (h : ∀ t ∈ ts, t.Printable r) :
    (ts.flatMap fun t => t.chars ++ [' ']).foldl (step r) (gap acc) =
      gap (ts.reverse ++ acc) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.foldl_append, scan_token r t acc h.1, ih _ h.2]
    simp [List.append_assoc]

public theorem lex_renderTokens (r : Reader) (ts : List Token) (h : ∀ t ∈ ts, t.Printable r) :
    lex r (renderTokens ts) = .ok ts := by
  unfold lex renderTokens
  rw [String.toList_ofList, scan_tokens r ts [] h]
  simp [finish, gap, flush]

end Silmaril.Calculi.ForspSyntax.Proofs
