module

public import Silmaril.Formats.JsonWire.Tokens.Defs
public import Silmaril.Formats.JsonWire.Encoding.Thms
public import Silmaril.Formats.JsonWire.Grammar.Thms

public section

namespace Silmaril.Proofs.Formats.JsonWire.Tokens

open Silmaril.Formats JsonWire Internal
open Silmaril.Formats.JsonWire.Tokens (isRfc lex? parsePrefix?)

private theorem printed_rfc {i : JsonIx} (tree : Syn Decimal i) :
    (printedTokens tree).all isRfc = true := by
  induction tree with
  | scalar s => cases s with
    | none => rfl
    | some a => cases a <;> rfl
  | list _ ih | map _ ih => simp [printedTokens, isRfc, ih]
  | nil | objNil => rfl
  | cons _ xs ih it | objCons _ _ xs ih it =>
    cases xs <;> simp_all [printedTokens, isRfc]

private theorem lexed_rfc {cs : List Char} {ts : List Token} (h : Lexes cs ts) :
    ts.all isRfc = true := by
  induction h with
  | nil => rfl
  | white _ _ ih => exact ih
  | token hl _ ih => cases hl <;> simp [isRfc, ih]

-- The declarative grammar fixes every separator. Restricted to RFC payloads,
-- each production is exactly the token printing of the corresponding constructor.
mutual
private theorem value_image {p : List Token} : TValue p → p.all isRfc = true →
    ∃ v : Ast, p = printedTokens v
  | .scalar (t := t) h, hr => by
    cases t <;> simp [Token.IsScalar, isRfc] at h hr
    case null => exact ⟨.scalar none, rfl⟩
    case bool b => exact ⟨.scalar (some (.bool b)), rfl⟩
    case string s => exact ⟨.scalar (some (.string s)), rfl⟩
    case number n =>
      cases n <;> simp at hr
      rename_i d
      exact ⟨.scalar (some (.number d)), rfl⟩
  | .array h, hr => by
    obtain ⟨xs, rfl⟩ := array_image h (by simpa [isRfc] using hr)
    exact ⟨.list xs, rfl⟩
  | .object h, hr => by
    obtain ⟨xs, rfl⟩ := object_image h (by simpa [isRfc] using hr)
    exact ⟨.map xs, rfl⟩

private theorem array_image {p : List Token} : TElems p → p.all isRfc = true →
    ∃ xs : Syn Decimal .arr, p = printedTokens xs ++ [.arrayClose]
  | .empty, _ => ⟨.nil, rfl⟩
  | .ne h, hr => by
    obtain ⟨v, xs, he⟩ := elements_image h hr
    exact ⟨.cons v xs, he⟩

private theorem elements_image {p : List Token} : TElemsNE p → p.all isRfc = true →
    ∃ (v : Ast) (xs : Syn Decimal .arr), p = printedTokens (.cons v xs) ++ [.arrayClose]
  | .last h, hr => by
    obtain ⟨v, rfl⟩ := value_image h (by simpa [isRfc] using hr)
    exact ⟨v, .nil, by simp [printedTokens]⟩
  | .cons h hs, hr => by
    simp only [List.all_append, List.all_cons, isRfc, Bool.true_and, Bool.and_eq_true] at hr
    obtain ⟨v, rfl⟩ := value_image h hr.1
    obtain ⟨w, xs, rfl⟩ := elements_image hs hr.2
    exact ⟨v, .cons w xs, by simp [printedTokens]⟩

private theorem object_image {p : List Token} : TMembers p → p.all isRfc = true →
    ∃ xs : Syn Decimal .obj, p = printedTokens xs ++ [.objectClose]
  | .empty, _ => ⟨.objNil, rfl⟩
  | .ne h, hr => by
    obtain ⟨k, v, xs, he⟩ := members_image h hr
    exact ⟨.objCons k v xs, he⟩

private theorem members_image {p : List Token} : TMembersNE p → p.all isRfc = true →
    ∃ (k : Units) (v : Ast) (xs : Syn Decimal .obj),
      p = printedTokens (.objCons k v xs) ++ [.objectClose]
  | .last (k := k) h, hr => by
    obtain ⟨v, rfl⟩ := value_image h (by simpa [isRfc] using hr)
    exact ⟨k, v, .objNil, by simp [printedTokens]⟩
  | .cons (k := k) h hs, hr => by
    simp only [List.all_append, List.all_cons, isRfc, Bool.true_and, Bool.and_eq_true] at hr
    obtain ⟨v, rfl⟩ := value_image h hr.1
    obtain ⟨j, w, xs, rfl⟩ := members_image hs hr.2
    exact ⟨k, v, .objCons j w xs, by simp [printedTokens]⟩
end

private theorem printed_prefix (v : Ast) (r : List Token) :
    parsePrefix? (printedTokens v ++ r) = some (v, r) := by
  unfold parsePrefix?
  rw [value?_printedTokens _ _ (by simp; omega)]
  simp only [bind, Option.bind_some, List.length_append, Nat.add_sub_cancel,
    List.take_left, printed_rfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun x : Option Ast => x.bind fun a => some (a, r)) (mapNumbers_finite v)

theorem parsePrefix?_eq_some_iff (ts : List Token) (v : Ast) (r : List Token) :
    parsePrefix? ts = some (v, r) ↔ ts = printedTokens v ++ r := by
  constructor
  · intro h
    have h' := h
    simp [parsePrefix?, Option.bind_eq_some_iff] at h'
    obtain ⟨a, ha, hr, _⟩ := h'
    obtain ⟨p, rfl, hp⟩ := value?_sound ha
    obtain ⟨w, rfl⟩ := value_image hp (by simpa using hr)
    rw [printed_prefix] at h
    cases h
    rfl
  · rintro rfl
    exact printed_prefix v r

theorem parse?_eq_some_iff (ts : List Token) (v : Ast) :
    Tokens.parse? ts = some v ↔ ts = printedTokens v := by
  simp [Tokens.parse?, Option.bind_eq_some_iff, parsePrefix?_eq_some_iff, and_left_comm]

theorem parse_lex (bytes : Bytes) : (lex? bytes).bind Tokens.parse? = JsonWire.parse? bytes := by
  unfold lex? tokensOf JsonWire.parse? parseDecimal? decode
  cases String.fromUTF8? bytes.data with
  | none => rfl
  | some text =>
    simp only [bind, Option.bind_some]
    cases h : lex .rfc8259 (text.toList.length + 1) 0 text.toList with
    | none => rfl
    | some l =>
      have hr := lexed_rfc (lexes_of_tokensOf (cs := text.toList) (ts := l.tokens) (by simp [tokensOf, h]))
      simp only [bind, Option.map_some, Option.bind_some, Tokens.parse?, parsePrefix?]
      cases value? .rfc8259 (2 * l.tokens.length + 1) l.tokens with
      | none => rfl
      | some p =>
        obtain ⟨v, rest⟩ := p
        cases rest with
        | nil =>
          simp only [Option.bind_some, List.length_nil, Nat.sub_zero, List.take_length, hr,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          simp [Option.bind_assoc]
          rfl
        | cons _ _ => simp [Option.bind_eq_some_iff]; grind

end Silmaril.Proofs.Formats.JsonWire.Tokens
