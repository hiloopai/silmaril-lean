module

public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs PF PF2 PF3 PF4 PF5 PF8 PR

variable {cs : Array Char} {i : Nat}

public theorem end_rule (h : i = cs.size) : best cs i = some (.eof, 0) := best_eof h

/-- After the fixed spellings, only single-scalar fallbacks can compete here. -/
private theorem later {c : Char} {r : Rule} {m : Nat} (h : cs[i]? = some c)
    (hc : c = ' ' ∨ c = ';')
    (hr : r ∈ ([.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
      .charHex, .eof, .complX, .any] : List Rule)) (hm : ruleMatch cs i r = some m) : m ≤ 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [int_none' h (by rcases hc with rfl | rfl <;> decide)] at hm; cases hm
  · rw [float_none' h (by rcases hc with rfl | rfl <;> decide) (by grind)] at hm; cases hm
  · rw [ident_none' h (by rcases hc with rfl | rfl <;> decide) (by grind)] at hm; cases hm
  · rw [string_none' h (by grind)] at hm; cases hm
  · rw [charPlain_none' h (by grind)] at hm; cases hm
  · rw [charEscape_none' h (by grind)] at hm; cases hm
  · rw [charUnicode_none' h (by grind)] at hm; cases hm
  · rw [charHex_none' h (by grind)] at hm; cases hm
  · rw [eof_none' h] at hm; cases hm
  · exact complX_le hm
  · exact any_le hm

private theorem only_semi {s : String} {t : Token} {m : Nat} (h : cs[i]? = some ';')
    (mem : (s, t) ∈ fixedTokens) (hm : ruleMatch cs i (.fixed s t) = some m) : s = ";" := by
  have table : fixedTokens.all (fun p => match p.1.toList with
      | [] => false
      | c :: _ => c != ';' || p.1 == ";") = true := by decide
  have entry := List.all_eq_true.mp table (s, t) mem
  cases hs : s.toList with
  | nil => simp [hs] at entry
  | cons c rest =>
    by_cases hc : c = ';'
    · simpa [hs, hc] using entry
    · rw [fixed_none' h hs hc] at hm; cases hm

public theorem semi_rule (h : cs[i]? = some ';') : best cs i = some (.fixed ";" .semi, 1) := by
  have mem : (";", Token.semi) ∈ fixedTokens := by decide
  obtain ⟨A, B, hAB⟩ := List.append_of_mem mem
  have hit : ruleMatch cs i (.fixed ";" .semi) = some 1 := by
    simp [ruleMatch, lit_eq, h]
  apply best_of_split (rules_split hAB) hit
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) | ⟨⟨s, t⟩, hmA, rfl⟩
    · rw [white_none' h (by decide) (by decide)] at hm; cases hm
    · rw [newline_none' h (by decide) (by decide)] at hm; cases hm
    · rw [lineComment_none' h (by decide)] at hm; cases hm
    · rw [blockComment_none' h (by decide)] at hm; cases hm
    · exact (not_mem_spellings_before hAB hmA (only_semi h (by rw [hAB]; simp [hmA]) hm)).elim
  · intro r hr m hm
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨⟨s, t⟩, hmB, rfl⟩ := List.mem_map.mp hr
      have eq := only_semi h (by rw [hAB]; simp [hmB]) hm
      obtain ⟨rfl, _⟩ := fixed_match hm
      simp [eq]
    · exact later h (.inr rfl) hr hm

public theorem spaces_rule {pre post : List Char} {n : Nat} (hn : 0 < n)
    (h : cs.toList = pre ++ List.replicate n ' ' ++ post)
    (hs : post.head? ≠ some ' ') (ht : post.head? ≠ some '\t') :
    best cs pre.length = some (.white, n) := by
  cases post with
  | cons c post => exact best_spaces hn h (by simpa using hs) (by simpa using ht)
  | nil =>
    have get (k : Nat) : cs[pre.length + k]? = (List.replicate n ' ')[k]? := by
      rw [← Array.getElem?_toList, ← List.getElem?_drop, h]; simp
    have h0 : cs[pre.length]? = some ' ' := by simpa [hn] using get 0
    have hit : ruleMatch cs pre.length .white = some n := by
      simp only [ruleMatch]
      rw [runLen_eq (k := n) (fun k hk => ⟨' ', by simp [get, hk], by decide⟩)
        (fun c hc => by simp [get] at hc)]
      simp [hn]
    apply best_of_split (pre := []) (post := [.newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex, .eof, .complX, .any]) (by rw [rules_eq]; simp) hit
    · simp
    · intro r hr m hm
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl | rfl) | ⟨⟨s, t⟩, mem, rfl⟩
        · rw [newline_none' h0 (by decide) (by decide)] at hm; cases hm
        · rw [lineComment_none' h0 (by decide)] at hm; cases hm
        · rw [blockComment_none' h0 (by decide)] at hm; cases hm
        · simp only [fx, fixed_none_of_head h0 (by decide) mem] at hm; cases hm
      · exact Nat.le_trans (later h0 (.inl rfl) hr hm) hn

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
