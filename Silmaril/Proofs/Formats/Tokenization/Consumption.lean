module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Formats.Tokenization.Partial
public import Silmaril.Formats.Tokenization.Total
import Silmaril.Proofs.Formats.Tokenization.Denotation

public section

namespace Silmaril.Proofs.Formats.Tokenization
universe u

open Silmaril.Formats.Tokenization

variable {Token : Type u} {R : Family Token}
variable {P : Bytes → Prop} {input rest spelling : Bytes} {n : Nat}

theorem postfix_iff_count :
    Postfix P input rest ↔
      Count P input (input.length - rest.length) ∧
        input.drop (input.length - rest.length) = rest := by
  constructor
  · rintro ⟨spelling, hp, rfl⟩
    simpa [Count] using hp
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

theorem count_iff_postfix (h : n ≤ input.length) :
    Count P input n ↔ Postfix P input (input.drop n) := by
  rw [postfix_iff_count]
  have hn : input.length - (input.drop n).length = n := by
    simp [List.length_drop]
    omega
  rw [hn]
  simp

theorem postfix_length_lt (hpos : ¬ P []) (h : Postfix P input rest) :
    rest.length < input.length := by
  obtain ⟨spelling, hp, rfl⟩ := h
  cases spelling with
  | nil => exact (hpos hp).elim
  | cons byte bytes => simp <;> omega

theorem postfix_lift_nil : Postfix (lift R []) input rest ↔ input = rest := by
  simp [Postfix, lift]

theorem postfix_lift_append {left right : List Token} :
    Postfix (lift R (left ++ right)) input rest ↔
      ∃ middle, Postfix (lift R left) input middle ∧
        Postfix (lift R right) middle rest := by
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨l, r, hl, hr, rfl⟩ := lift_append.mp h
    exact ⟨r ++ rest, ⟨l, hl, List.append_assoc ..⟩, ⟨r, hr, rfl⟩⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, ⟨r, hr, rfl⟩⟩
    exact ⟨l ++ r, lift_append.mpr ⟨l, r, hl, hr, rfl⟩, (List.append_assoc ..).symm⟩

theorem postfix_lift_cons {token : Token} {tokens : List Token} :
    Postfix (lift R (token :: tokens)) input rest ↔
      ∃ middle, Postfix (R token) input middle ∧ Postfix (lift R tokens) middle rest := by
  simpa only [List.singleton_append, Postfix, lift_singleton] using
    (postfix_lift_append (R := R) (left := [token]) (right := tokens)
      (input := input) (rest := rest))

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

theorem graph_prefixCoherent (encode : Token → Bytes) : PrefixCoherent (graph encode) :=
  prefixCoherent_iff.mpr fun ⦃_ _ _⦄ h₁ h₂ _ => h₁.trans h₂.symm

theorem lift_prefixCoherent (h : PrefixCoherent R) : PrefixCoherent (lift R) := by
  intro tokens
  induction tokens with
  | nil =>
    intro _ _ _ hl hr
    exact (postfix_lift_nil.mp hl).symm.trans (postfix_lift_nil.mp hr)
  | cons token tokens ih =>
    intro _ _ _ hl hr
    obtain ⟨lm, hl, hlt⟩ := postfix_lift_cons.mp hl
    obtain ⟨rm, hr, hrt⟩ := postfix_lift_cons.mp hr
    have he := h hl hr
    exact ih (he ▸ hlt) hrt

theorem prefixCoherent_of_complete {consume : Token → Bytes → Option Bytes}
    (h : Complete R consume) : PrefixCoherent R :=
  fun ⦃_ _ _ _⦄ hl hr => Option.some.inj ((h hl).symm.trans (h hr))

theorem consumeLiteral_eq_some {literal : Bytes} :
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

theorem consumeLiteral_exact (encode : Token → Bytes) (token : Token) :
    consumeLiteral (encode token) input = some rest ↔ Postfix (graph encode token) input rest := by
  simp [consumeLiteral_eq_some, Postfix, graph]

variable {consume : Token → Bytes → Option Bytes}

theorem consumeList_append (left right : List Token) :
    consumeList consume (left ++ right) input =
      (consumeList consume left input).bind (consumeList consume right) := by
  induction left generalizing input with
  | nil => rfl
  | cons token tokens ih =>
    simp only [List.cons_append, consumeList, Option.bind_assoc]
    congr 1
    funext middle
    exact ih

theorem consumeList_sound (h : Sound R consume) : Sound (lift R) (consumeList consume) := by
  intro tokens
  induction tokens with
  | nil => simp [consumeList, postfix_lift_nil]
  | cons token tokens ih =>
    intro input rest hs
    obtain ⟨middle, hstep, htail⟩ := Option.bind_eq_some_iff.mp hs
    exact postfix_lift_cons.mpr ⟨middle, h hstep, ih htail⟩

theorem consumeList_complete (h : Complete R consume) :
    Complete (lift R) (consumeList consume) := by
  intro tokens
  induction tokens with
  | nil => simp [consumeList, postfix_lift_nil]
  | cons token tokens ih =>
    intro input rest hs
    obtain ⟨middle, hstep, htail⟩ := postfix_lift_cons.mp hs
    exact Option.bind_eq_some_iff.mpr ⟨middle, h hstep, ih htail⟩

theorem consumeList_exact (hs : Sound R consume) (hc : Complete R consume)
    {tokens : List Token} :
    consumeList consume tokens input = some rest ↔ Postfix (lift R tokens) input rest :=
  ⟨fun h => consumeList_sound hs h, fun h => consumeList_complete hc h⟩

theorem consumeList_literals (encode : Token → Bytes) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input =
      consumeLiteral (encodeList encode tokens) input := by
  have hs : Sound (graph encode) (fun token => consumeLiteral (encode token)) := by
    intro token _ _ h
    exact (consumeLiteral_exact encode token).mp h
  have hc : Complete (graph encode) (fun token => consumeLiteral (encode token)) := by
    intro token _ _ h
    exact (consumeLiteral_exact encode token).mpr h
  apply Option.ext
  intro rest
  rw [consumeList_exact hs hc, lift_graph, consumeLiteral_eq_some]
  simp [Postfix, graph]

theorem consumeList_progress (hs : Sound R consume) (hp : Positive R) {tokens : List Token}
    (hne : tokens ≠ []) (h : consumeList consume tokens input = some rest) :
    rest.length < input.length :=
  postfix_length_lt (fun hn => lift_ne_nil hp hne hn rfl) (consumeList_sound hs h)

end Silmaril.Proofs.Formats.Tokenization
