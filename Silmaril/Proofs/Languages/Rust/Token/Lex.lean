module

public import Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.Lex
import Init.Data.String.Lemmas.Intercalate

namespace Silmaril.Languages.Rust

private theorem scan_reconstruct (chars : List Char) (offset : Nat) (reversed : List Lexeme)
    {out : List Lexeme} (h : scan chars offset reversed = .ok out) :
    out.flatMap (·.text.toList) = reversed.reverse.flatMap (·.text.toList) ++ chars := by
  induction chars, offset, reversed using scan.induct generalizing out with
  | case1 offset reversed =>
    simp only [scan.eq_def, Except.ok.injEq] at h
    subst out
    simp
  | case2 offset reversed c rest kind width step text stop ih =>
    rw [scan.eq_def] at h
    simp only [step] at h
    rw [ih h, List.reverse_cons, List.flatMap_append]
    simp only [text, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.toList_ofList,
      List.append_assoc, List.cons_append, List.take_append_drop]
  | case3 offset reversed c rest code width message step =>
    rw [scan.eq_def] at h
    simp [step] at h

public theorem Proofs.lex_lossless {source : String} {raw : RawStream}
    (h : lex source = .ok raw) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧ raw.eofByte = source.utf8ByteSize := by
  simp only [lex] at h
  split at h
  · contradiction
  · cases hs : scan source.toList 0 [] with
    | error d => simp [hs, Except.map] at h
    | ok lexemes =>
      simp only [hs, Except.map, Except.ok.injEq] at h
      subst raw
      refine ⟨String.toList_inj.mp ?_, rfl⟩
      simpa [String.toList_join, List.flatMap_map, Function.comp_def] using
        scan_reconstruct source.toList 0 [] hs

end Silmaril.Languages.Rust
