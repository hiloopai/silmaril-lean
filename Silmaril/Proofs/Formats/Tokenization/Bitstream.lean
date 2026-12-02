module

public import Silmaril.Formats.Tokenization.Bitstream.Defs

public section
namespace Silmaril.Proofs.Formats.Tokenization.Bitstream
open Silmaril.Formats.Tokenization.Bitstream

variable {Token : Type} {R : Family Token}
variable {P : Bits → Prop} {input rest spelling : Bits}

theorem postfix_iff_count :
    Postfix P input rest ↔ Count P input (input.length - rest.length) ∧
      input.drop (input.length - rest.length) = rest := by
  constructor
  · rintro ⟨spelling, hp, rfl⟩; simpa [Count] using hp
  · rintro ⟨⟨_, hp⟩, hr⟩
    exact ⟨_, hp, (List.take_append_drop ..).symm.trans (congrArg (_ ++ ·) hr)⟩

theorem consumedPrefix_iff_count :
    ConsumedPrefix P input spelling ↔
      Count P input spelling.length ∧ input.take spelling.length = spelling := by
  constructor
  · rintro ⟨hp, hi⟩
    have he := (List.prefix_iff_eq_take.mp hi).symm
    exact ⟨⟨hi.length_le, he.symm ▸ hp⟩, he⟩
  · rintro ⟨⟨_, hp⟩, he⟩
    exact ⟨he ▸ hp, List.prefix_iff_eq_take.mpr he.symm⟩

theorem postfix_length_lt (positive : ¬ P []) (h : Postfix P input rest) :
    rest.length < input.length := by
  obtain ⟨spelling, hp, rfl⟩ := h
  cases spelling with
  | nil => exact (positive hp).elim
  | cons bit bits => simp; omega

theorem prefixCoherent_iff :
    PrefixCoherent R ↔
      ∀ ⦃token left right⦄, R token left → R token right → left <+: right → left = right := by
  constructor
  · intro h token left right hl hr hp
    obtain ⟨rest, rfl⟩ := hp
    have he : rest = [] := h ⟨left, hl, rfl⟩ ⟨left ++ rest, hr, by simp⟩
    simp [he]
  · rintro h token input lrest rrest ⟨left, hl, hleft⟩ ⟨right, hr, hright⟩
    have he := hleft.symm.trans hright
    have hle : left <+: input := ⟨lrest, hleft.symm⟩
    have hre : right <+: input := ⟨rrest, hright.symm⟩
    have hp : left = right := by
      rcases List.prefix_or_prefix_of_prefix hle hre with hp | hp
      · exact h hl hr hp
      · exact (h hr hl hp).symm
    exact List.append_cancel_left (hp ▸ he)

theorem consumeLiteral_eq_some {literal : Bits} :
    consumeLiteral literal input = some rest ↔ input = literal ++ rest := by
  by_cases h : literal <+: input
  · have ht := List.prefix_iff_eq_take.mp h
    have he : literal ++ input.drop literal.length = input :=
      (congrArg (· ++ input.drop literal.length) ht).trans (List.take_append_drop ..)
    rw [consumeLiteral, ite_eq_left (List.isPrefixOf_iff_prefix.mpr h), Option.some.injEq]
    exact ⟨fun hr => he.symm.trans (congrArg (literal ++ ·) hr),
      fun hr => List.append_cancel_left (he.trans hr)⟩
  · have hf : literal.isPrefixOf input = false :=
      Bool.eq_false_iff.mpr (fun ht => h (List.isPrefixOf_iff_prefix.mp ht))
    simp [consumeLiteral, hf]
    exact fun he => h ⟨rest, he.symm⟩

theorem consumeList_append {consume : Token → Bits → Option Bits} (left right : List Token) :
    consumeList consume (left ++ right) input =
      (consumeList consume left input).bind (consumeList consume right) := by
  induction left generalizing input with
  | nil => rfl
  | cons token tokens ih =>
    simp only [List.cons_append, consumeList, Option.bind_assoc]
    congr 1
    funext middle
    exact ih

theorem consumeList_literals (encode : Token → Bits) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input =
      consumeLiteral (encodeList encode tokens) input := by
  induction tokens generalizing input with
  | nil => simp [consumeList, consumeLiteral, encodeList]
  | cons token tokens ih =>
    apply Option.ext
    intro rest
    simp only [consumeList, Option.bind_eq_some_iff, ih, consumeLiteral_eq_some,
      encodeList, List.flatMap_cons]
    constructor
    · rintro ⟨middle, rfl, rfl⟩; exact (List.append_assoc ..).symm
    · intro h
      exact ⟨encodeList encode tokens ++ rest, h.trans (List.append_assoc ..), rfl⟩

theorem finish_eq_some_iff {Value : Type} {parse : Bits → Option (Value × Bits)} {value : Value} :
    finish parse input = some value ↔ parse input = some (value, []) := by
  unfold finish
  cases h : parse input with
  | none => simp
  | some result =>
    rcases result with ⟨v, tail⟩
    cases tail <;> simp

theorem grammar_sequence {N : Type} {body : N → Silmaril.Formats.Grammar.Ebnf.Expr Bool N}
    {a b : Silmaril.Formats.Grammar.Ebnf.Expr Bool N} :
    Postfix (grammar body (.sequence a b)) input rest ↔
      ∃ middle, Postfix (grammar body a) input middle ∧ Postfix (grammar body b) middle rest := by
  constructor
  · rintro ⟨bits, derivation, rfl⟩
    cases derivation with
    | sequence ha hb => exact ⟨_, ⟨_, ha, List.append_assoc ..⟩, ⟨_, hb, rfl⟩⟩
  · rintro ⟨middle, ⟨left, hl, rfl⟩, ⟨right, hr, rfl⟩⟩
    exact ⟨left ++ right, .sequence hl hr, (List.append_assoc ..).symm⟩

theorem octetsMSB_length (bytes : List UInt8) : (octetsMSB bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
    change (List.ofFn (fun i : Fin 8 => byte.toNat.testBit (7 - i.val)) ++
      octetsMSB bytes).length = 8 * (bytes.length + 1)
    simp only [List.length_append, List.length_ofFn, ih, Nat.mul_succ]
    omega

theorem postfix_of_bytes {R : Silmaril.Formats.Tokenization.Family Token}
    {token : Token} {input rest : List UInt8}
    (h : Silmaril.Formats.Tokenization.Postfix (R token) input rest) :
    Postfix (ofBytes R token) (octetsMSB input) (octetsMSB rest) := by
  obtain ⟨spelling, hs, rfl⟩ := h
  exact ⟨octetsMSB spelling, ⟨spelling, hs, rfl⟩, List.flatMap_append⟩

end Silmaril.Proofs.Formats.Tokenization.Bitstream
