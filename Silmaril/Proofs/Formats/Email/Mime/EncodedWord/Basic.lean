module

public import Silmaril.Formats.Email.Mime.EncodedWord.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.EncodedWord

open Silmaril.Formats.Email.Mime
open Silmaril.Formats.Email.Mime.EncodedWord

theorem fields_sound {w : Octets} {f : Fields} (h : fields? w = some f) :
    w = f.wire ∧ w.length ≤ 75 ∧ f.lexical := by
  unfold fields? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i cs enc content hs
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact ⟨(List.intercalate_splitOn (xs := w) 63).symm.trans
    (congrArg (List.intercalate [63]) hs), by assumption, by assumption⟩

theorem fields_wire {f : Fields} (lex : f.lexical) (bound : f.wire.length ≤ 75) :
    fields? f.wire = some f := by
  have noDelim (xs : Octets) (pred : UInt8 → Bool) (bad : pred 63 = false)
      (ok : xs.all pred) : 63 ∉ xs := by
    intro h
    simpa [bad] using List.all_eq_true.mp ok 63 h
  have ok := lex
  simp only [Fields.lexical, Bool.and_eq_true] at ok
  have hs : ∀ l ∈ f.parts, (63 : UInt8) ∉ l := by
    simp only [Fields.parts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    exact ⟨by decide, noDelim _ tokenChar rfl ok.1.1.1.1.2,
      noDelim _ tokenChar rfl ok.1.1.2, noDelim _ textChar rfl ok.2, by rintro _ rfl; decide⟩
  have hsplit := List.splitOn_intercalate 63 hs (by simp [Fields.parts])
  change f.wire.splitOn 63 = f.parts at hsplit
  simp only [fields?, ite_eq_left bound, hsplit, Fields.parts, ite_eq_left lex]

theorem content_sound {ctx : Context} {m : Method} {w p : Octets}
    (h : decodeContent? ctx m w = some p) : Content ctx m w p := by
  cases m with
  | b => exact (Base64.decodeChars_sound .std true _ _ h).symm
  | q =>
    obtain ⟨cert, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact cert.property

private theorem digit_widen : ∀ i : Fin 64,
    Char.ofNat ((Base64.Alphabet.std.digit i).toNat % 256) =
    Base64.Alphabet.std.digit i := by decide

private theorem widen_digits : ∀ p : Octets,
    widen (Transfer.B64.digits p) = Base64.encodeChars .std true p
  | [] => rfl
  | [_] => by simp [widen, Transfer.B64.digits, Base64.encodeChars, Base64.Alphabet.enc1,
      Base64.Alphabet.dig, digit_widen]
  | [_, _] => by simp [widen, Transfer.B64.digits, Base64.encodeChars, Base64.Alphabet.enc2,
      Base64.Alphabet.dig, digit_widen]
  | a :: b :: c :: rest => by
    simpa [widen, Transfer.B64.digits, Base64.encodeChars, Base64.Alphabet.enc3,
      Base64.Alphabet.dig, digit_widen] using widen_digits rest

private theorem escape_byte : ∀ b : UInt8, Transfer.QP.escaped? .recover
    (Transfer.QP.upperDigit (b.toNat / 16)) (Transfer.QP.upperDigit (b.toNat % 16)) =
    some b := by decide +kernel

private theorem read_quoted (ctx : Context) (p : Octets) :
    ∃ cert, readQ ctx (p.flatMap Transfer.QP.quoteOctet) = some cert ∧ cert.val = p := by
  induction p with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons b rest ih =>
    obtain ⟨cert, h, hp⟩ := ih
    refine ⟨⟨b :: cert.val, .hex (escape_byte b) cert.property⟩, ?_, congrArg (b :: ·) hp⟩
    change readQ ctx (61 :: _ :: _ :: rest.flatMap Transfer.QP.quoteOctet) = _
    rw [readQ]
    split
    · rename_i he
      rw [escape_byte b] at he
      contradiction
    · rename_i v he
      have hv : b = v := Option.some.inj ((escape_byte b).symm.trans he)
      subst v
      simp [h]
      rfl

theorem content_roundtrip (ctx : Context) (m : Method) (p : Octets) :
    decodeContent? ctx m (encodeContent m p) = some p := by
  cases m with
  | b => simp [decodeContent?, encodeContent, widen_digits]
  | q =>
    obtain ⟨cert, h, hp⟩ := read_quoted ctx p
    simp [decodeContent?, encodeContent, h, hp]

theorem receive_sound {s : Site} {wire : Octets} {v : Value} (h : receive s wire = .decoded v) :
    Decodes s wire v := by
  unfold receive at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i f hf
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  obtain ⟨wireEq, bound, lex⟩ := fields_sound hf
  exact ⟨_, _, _, by simp_all, wireEq, bound, lex, by assumption, rfl,
    content_sound (by assumption), by assumption, by assumption⟩

private theorem permits_receive (s : Site) (h : s.permits .generate) : s.permits .receive := by
  obtain ⟨c, l, r⟩ := s
  cases c <;> cases l <;> cases r <;> first | exact h | rfl

theorem generate_roundtrip {s : Site} {cs : Charset} {m : Method} {p w : Octets}
    (h : generate? s cs m p = some w) :
    ∃ t, cs.interpret p = some t ∧ receive s w = .decoded ⟨cs.label, p, t⟩ := by
  let f := Fields.mk cs.label m.label (encodeContent m p)
  simp only [generate?, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, hsite, t, ht, _, hword, rfl⟩ := h
  split at hsite <;> try contradiction
  split at hword <;> try contradiction
  have hf : f.lexical && f.wire.length ≤ 75 := by assumption
  obtain ⟨hlex, hlen⟩ := Bool.and_eq_true_iff.mp hf
  have hcs : charset? cs.label = some cs := by cases cs <;> decide
  have hm : method? m.label = some m := by cases m <;> rfl
  have placed := permits_receive s (by assumption)
  refine ⟨t, ht, ?_⟩
  change receive s f.wire = _
  simp [receive, placed, fields_wire hlex (of_decide_eq_true hlen), f, hm,
    content_roundtrip, hcs, ht]

end Silmaril.Proofs.Formats.Email.Mime.EncodedWord
