module

public import Silmaril.Formats.Grammar.Prefix.Thms
public import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
public import Silmaril.Formats.Grammar.Defs
public import Silmaril.Formats.Tokenization.MonadicThms

/-!
# Cookbook Recipe 2: Ordered Byte-Prefix Combinators

Demonstrates:
1. Compositional `Models` proofs and exact input splits via `observe` / `observe_iff`.
2. Operational remainder vs. an explicit full-input check (`rest = []`).
3. Deterministic ordered `Option` choice vs. relational (`Ebnf.Derives`) and list-valued
   (`Tokenization.Parser`) alternatives.
4. Negative regressions: left-branch backtracking on failure, no-backtracking past a
   committed left success, zero-progress `many` guard, and fabricated-remainder rejection.

Run:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.OrderedPrefix
```
-/

namespace Silmaril.Formats.Cookbook.OrderedPrefix

open Silmaril.Formats.Grammar.Prefix
  (Parser Spec Models observe observe_iff literal oneOf take bind orElse many
   literal_models oneOf_models take_models bind_models orElse_models)
open Silmaril.Formats.Grammar.Alphabet (digit)

private abbrev ByteList := Silmaril.Formats.Tokenization.Bytes

/-! ## 1. Composing a prefix parser with an independent `Spec` -/

/-- Match tag `"ok"` or `"k"`, followed by `'='` (`0x3D`) or `':'` (`0x3A`),
then exactly two payload bytes. -/
private def taggedPair : Parser ByteList :=
  bind (orElse (literal [0x6F, 0x6B]) (fun () => literal [0x6B])) fun _ =>
    bind (oneOf [0x3D, 0x3A]) fun _ =>
      take 2

private def taggedPairSpec : Spec ByteList :=
  Spec.bind (Spec.orElse (Spec.literal [0x6F, 0x6B]) (Spec.literal [0x6B])) fun _ =>
    Spec.bind (Spec.satisfy fun b => b ∈ ([0x3D, 0x3A] : ByteList)) fun _ =>
      Spec.take 2

private theorem taggedPair_models : Models taggedPair taggedPairSpec :=
  bind_models
    (orElse_models (q := fun () => literal [0x6B]) (literal_models _) (literal_models _))
    fun _ => bind_models (oneOf_models _) fun _ => take_models 2

-- Positive: `observe` returns value, byte stop offset `[0, stop)`, and unconsumed remainder.
example : observe taggedPair [0x6F, 0x6B, 0x3D, 0x31, 0x32, 0x3B] =
    some ⟨[0x31, 0x32], 5, [0x3B]⟩ := by decide +kernel

-- Positive: failed left branch `"ok"` retries `"k"` at the original input.
example : observe taggedPair [0x6B, 0x3A, 0x39, 0x38, 0x0A] =
    some ⟨[0x39, 0x38], 4, [0x0A]⟩ := by decide +kernel

-- Any observed hit yields both the relational `Spec` and an exact input split `input = consumed ++ rest`.
example :
    taggedPairSpec [0x6B, 0x3A, 0x39, 0x38, 0x0A] [0x39, 0x38] [0x0A] ∧
      ∃ consumed : ByteList,
        [0x6B, 0x3A, 0x39, 0x38, 0x0A] = consumed ++ [0x0A] ∧ 4 = consumed.length :=
  (observe_iff taggedPair_models [0x6B, 0x3A, 0x39, 0x38, 0x0A]
    ⟨[0x39, 0x38], 4, [0x0A]⟩).mp (by decide +kernel)

-- Negative: bad separator or truncated payload fails (`none`).
example : observe taggedPair [0x6B, 0x20, 0x39, 0x38] = none ∧
    observe taggedPair [0x6B, 0x3A, 0x39] = none := by decide +kernel

/-! ## 2. Prefix remainder vs. explicit full-input check -/

/-- Require a prefix parser to consume the entire byte list (empty remainder). -/
private def parseFull {α : Type} (p : Parser α) (input : ByteList) : Option α :=
  match observe p input with
  | some obs => if obs.rest.isEmpty then some obs.value else none
  | none => none

-- Positive: full-input wrapper succeeds when all bytes are consumed.
example : parseFull taggedPair [0x6B, 0x3A, 0x39, 0x38] = some [0x39, 0x38] := by decide +kernel

-- Negative: trailing bytes succeed under `observe` (with remainder `[0x0A]`),
-- but are rejected by `parseFull`.
example : (observe taggedPair [0x6B, 0x3A, 0x39, 0x38, 0x0A]).isSome = true ∧
    parseFull taggedPair [0x6B, 0x3A, 0x39, 0x38, 0x0A] = none := by decide +kernel

/-! ## 3. Deterministic ordered choice vs. relational / list-valued acceptance -/

private def shortFirst : Parser ByteList :=
  orElse (literal [0x61]) (fun () => literal [0x61, 0x62])

private def longFirst : Parser ByteList :=
  orElse (literal [0x61, 0x62]) (fun () => literal [0x61])

-- Deterministic ordered choice commits to the first succeeding branch `"a"` on `"abc"`,
-- so a subsequent `literal "c"` does NOT backtrack to `"ab"` and fails (`none`).
-- Putting the longer branch first succeeds.
example :
    observe shortFirst [0x61, 0x62, 0x63] = some ⟨[0x61], 1, [0x62, 0x63]⟩ ∧
    bind shortFirst (fun _ => literal [0x63]) [0x61, 0x62, 0x63] = none ∧
    observe (bind longFirst (fun _ => literal [0x63])) [0x61, 0x62, 0x63] =
      some ⟨[0x63], 3, []⟩ := by decide +kernel

-- By contrast, list-valued `Tokenization.Parser` retains both branches, so the continuation succeeds.
private def nondetHeader : Silmaril.Formats.Tokenization.Parser ByteList :=
  Silmaril.Formats.Tokenization.Parser.orElse
    (Silmaril.Formats.Tokenization.Parser.literal [0x61])
    (fun () => Silmaril.Formats.Tokenization.Parser.literal [0x61, 0x62])

example :
    Silmaril.Formats.Tokenization.Parser.bind nondetHeader
      (fun _ => Silmaril.Formats.Tokenization.Parser.literal [0x63])
      [0x61, 0x62, 0x63] = [([0x63], [])] := by decide +kernel

-- Declarative `Ebnf.Derives` also accepts `"abc"` relationally via the right alternative.
example : Silmaril.Formats.Grammar.Ebnf.Derives (fun _ : Unit => .empty)
    (.sequence (.alternative (.terminal 0x61) (.sequence (.terminal 0x61) (.terminal 0x62)))
      (.terminal 0x63)) ([0x61, 0x62, 0x63] : ByteList) :=
  .sequence (.right (.sequence (.terminal 0x61) (.terminal 0x62))) (.terminal 0x63)

/-! ## 4. Repetition progress guard, ASCII-class runs, and remainder integrity -/

-- Positive: greedy repetition of a consuming parser stops at the first non-matching byte.
example : observe digit.manyBytes [0x31, 0x32, 0x33, 0x2C, 0x34] =
    some ⟨[0x31, 0x32, 0x33], 3, [0x2C, 0x34]⟩ := by decide +kernel

-- Negative: `many` fails when a successful step does not strictly shrink the remainder.
example : many (literal []) [0x61] = none := by decide +kernel

-- Negative: `observe` rejects a parser that fabricates a non-suffix remainder.
example : observe (fun _ => some ((), [0xFF])) [0x01, 0x02] = none := by decide +kernel

end Silmaril.Formats.Cookbook.OrderedPrefix
