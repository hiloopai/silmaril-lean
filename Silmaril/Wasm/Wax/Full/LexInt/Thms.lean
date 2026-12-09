module

public import Silmaril.Wasm.Wax.Full.LexInt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt

/-! # Decimal `INT` tokens of the production Wax lexer

At scalar index `pre.length` of a source whose scalars are `pre ++ ds ++ c :: post`, with `ds` a
canonical decimal run (`DecRun`) and `c` a scalar that ends it (`IntStop`), the production
`Lex.step` emits exactly one `INT` token:

* **spelling:** `.int (String.ofList ds)`, the run's exact text;
* **location:** `src.loc pre.length (pre.length + ds.length)`;
* **advance:** to `pre.length + ds.length`, the stop scalar.

`best_int` is the underlying rule choice (`int` wins with the run's length). `step_nat` is the
form for the canonical spelling `toString n` of a natural number. This is a single-step lemma:
splicing it into a whole `lex`, location erasure and `parseString` are separate follow-ups.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex

/-- The winning rule at the start of a decimal run is `int`, with the run's length. -/
theorem best_int {cs : Array Char} {pre ds post : List Char} {c : Char} (hds : DecRun ds)
    (hc : IntStop c) (h : cs.toList = pre ++ ds ++ c :: post) :
    best cs pre.length = some (.int, ds.length) :=
  Proofs.Wasm.Wax.Full.LexInt.best_int hds hc h

/-- **The `INT` step:** exact spelling, location and advance. -/
theorem step_int {src : LexSource} {pre ds post : List Char} {c : Char} (hds : DecRun ds)
    (hc : IntStop c) (h : src.chars.toList = pre ++ ds ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.int (String.ofList ds), src.loc pre.length (pre.length + ds.length)⟩,
        pre.length + ds.length) :=
  Proofs.Wasm.Wax.Full.LexInt.step_int hds hc h

/-- The lexer's digit test is `Char.isDigit`. -/
theorem isDigit_eq (c : Char) : Lex.isDigit c = c.isDigit := by
  simp [Lex.isDigit, Char.isDigit, Char.le_def, UInt32.le_iff_toNat_le]

/-- The canonical decimal spelling of a natural number is a decimal run. -/
theorem decRun_toString (n : Nat) : DecRun (toString n).toList := by
  show DecRun (Nat.repr n).toList
  rw [Nat.toList_repr]
  exact ⟨Nat.toDigits_ne_nil, fun d hd => by
    rw [isDigit_eq]; exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hd⟩

/-- **The `INT` step for `toString n`.** -/
theorem step_nat {src : LexSource} {pre post : List Char} {c : Char} (n : Nat) (hc : IntStop c)
    (h : src.chars.toList = pre ++ (toString n).toList ++ c :: post) :
    Lex.step src pre.length =
      .ok (some ⟨.int (toString n), src.loc pre.length (pre.length + (toString n).toList.length)⟩,
        pre.length + (toString n).toList.length) := by
  rw [step_int (decRun_toString n) hc h, String.ofList_toList]

end Silmaril.Wasm.Wax.Full.LexInt
