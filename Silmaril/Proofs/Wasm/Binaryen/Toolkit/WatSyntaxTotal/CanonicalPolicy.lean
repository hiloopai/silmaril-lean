module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # The canonical-parser policy: rejection of the new heads and preservation

**Disabled-policy rejection (in-kernel theorems).** `callIndirect_head_none` and
`returnCallIndirect_head_none`: with the disabled policy `{}` (the default), a token list headed by
`call_indirect` or `return_call_indirect` is rejected for every fuel and **every** tail, including
no operands and one operand: the statements quantify over an arbitrary tail `xs`, and the proof
covers every tail shape. With at least two operands the head meets its new arm, which returns
`none` when disabled; with fewer it reaches `parseNullary?`, which is `none`.

**Pre-change evidence (not a theorem of this tree).** The same two statements, with the same
names, were checked in this file against the unmodified canonical parser in the commit before the
kernel change (base `9e03db79`). The disabled policy and the pre-change parser therefore agree on
these heads. Lean cannot state an equation between the two parsers across commits, so this is
recorded evidence, not a theorem.

**Preservation.** `mono` proves, by induction on fuel over the one shared mutual
`parseInstructionsFuel?`/`parseStructuredFuel?` match, that every disabled-policy success is a
success, with the same result, under any policy. It lifts through `parseInstructions?`,
`parseFunction?`, `parseFields?` and `parseModule?` to `parseCanonicalWith?_mono`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem callIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "call_indirect" :: xs) = none := by
  have hd : (parseNullary? "call_indirect").isNone = true := by decide +kernel
  cases fuel with
  | zero => rfl
  | succ f =>
    rcases xs with _ | ⟨t, _ | ⟨tu, _ | ⟨r, rest⟩⟩⟩ <;>
      simp_all [parseInstructionsFuel?]

theorem returnCallIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "return_call_indirect" :: xs) = none := by
  have hd : (parseNullary? "return_call_indirect").isNone = true := by decide +kernel
  cases fuel with
  | zero => rfl
  | succ f =>
    rcases xs with _ | ⟨t, _ | ⟨tu, _ | ⟨r, rest⟩⟩⟩ <;>
      simp_all [parseInstructionsFuel?]

/-- **Disabled-policy successes are preserved by every policy**, for the instruction and structured
parsers. -/
theorem mono (q : CanonicalPolicy) : ∀ fuel,
    (∀ xs r, parseInstructionsFuel? fuel xs {} = some r →
      parseInstructionsFuel? fuel xs q = some r) ∧
    (∀ x i, parseStructuredFuel? fuel x {} = some i → parseStructuredFuel? fuel x q = some i) := by
  intro fuel
  induction fuel with
  | zero => exact ⟨fun _ _ h => by simp [parseInstructionsFuel?] at h,
      fun _ _ h => by simp [parseStructuredFuel?] at h⟩
  | succ f ih =>
    obtain ⟨ihI, ihS⟩ := ih
    refine ⟨fun xs r h => ?_, fun x i h => ?_⟩
    · rw [parseInstructionsFuel?.eq_def] at h ⊢
      split at h <;> simp_all [Option.bind_eq_some_iff] <;> (try grind)
      split <;> simp_all [Option.bind_eq_some_iff] <;> grind
    · rw [parseStructuredFuel?.eq_def] at h ⊢
      split at h
      · simp at h
      · obtain rfl : f = _ := Nat.succ.inj ‹f + 1 = _›
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        refine Option.bind_eq_some_iff.mpr ⟨a, ha, ?_⟩
        split at h <;> simp_all [Option.bind_eq_some_iff]
        · obtain ⟨bt, h1, b, h2, h3⟩ := h
          exact ⟨bt, h1, b, ihI _ _ h2, h3⟩
        · obtain ⟨bt, h1, b, h2, h3⟩ := h
          exact ⟨bt, h1, b, ihI _ _ h2, h3⟩
        · obtain ⟨y, hy, h⟩ := h
          refine ⟨y, hy, ?_⟩
          split at h <;> simp_all [Option.bind_eq_some_iff]
          obtain ⟨z, hz, h⟩ := h
          refine ⟨z, hz, ?_⟩
          split at h <;> simp_all [Option.bind_eq_some_iff]
          obtain ⟨bt, h1, l, h2, rr, h3, h4⟩ := h
          exact ⟨bt, h1, l, ihI _ _ h2, rr, ihI _ _ h3, h4⟩

theorem parseInstructions?_mono (q : CanonicalPolicy) {xs : List Text.SExp} {r : List Instr}
    (h : parseInstructions? xs = some r) : parseInstructions? xs q = some r :=
  (mono q _).1 _ _ h

theorem parseFunction?_mono (q : CanonicalPolicy) {x : Text.SExp} {f : Func}
    (h : parseFunction? x = some f) : parseFunction? x q = some f := by
  unfold parseFunction? at h ⊢
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨a, ha, ?_⟩
  split at h
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [ht, hl, parseInstructions?_mono q hb]
    exact h
  · simp at h

theorem parseFields?_mono (q : CanonicalPolicy) :
    ∀ {xs : List Text.SExp} {m : Wasm.Module}, parseFields? xs = some m → parseFields? xs q = some m
  | [], _, h => h
  | x :: xs, m, h => by
    simp only [parseFields?, Option.bind_eq_bind] at h ⊢
    obtain ⟨m₀, hm₀, h⟩ := Option.bind_eq_some_iff.mp h
    rw [parseFields?_mono q hm₀, Option.bind_some]
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ha, Option.bind_some]
    split at h
    all_goals first
      | (obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
         simp only [parseFunction?_mono q hf, Option.bind_some, h])
      | exact h

theorem parseModule?_mono (q : CanonicalPolicy) {x : Text.SExp} {m : Wasm.Module}
    (h : parseModule? x = some m) : parseModule? x q = some m := by
  unfold parseModule? at h ⊢
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨a, ha, ?_⟩
  split at h
  · obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨b, hb, ?_⟩
    split at h
    · exact parseFields?_mono q h
    · simp at h
  · simp at h

/-- **Canonical-parser preservation** from the disabled policy to any policy. -/
theorem parseCanonicalWith?_mono (q : CanonicalPolicy) {x : Text.SExp} {m : Wasm.Module}
    (h : parseCanonical? x = some m) : parseCanonicalWith? q x = some m := by
  unfold parseCanonical? at h
  unfold parseCanonicalWith? at h ⊢
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  rw [parseModule?_mono q ha]
  exact h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
