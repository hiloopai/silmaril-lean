module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs
public import Silmaril.Formats.SExp.WatRender.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex

/-! # Wax's native printer on flat lines of plain words, read by the production lexer

This is a lexical theorem about the native printer's instruction layout `Wat.instrLines` /
`Wat.renderInstrs` and the production WAT lexer `lexGo .core3`. It is reusable: it is stated for
any instructions, under explicit per-instruction conditions, and then instantiated at two
families.

**The condition** `FlatAt d i ws` (`FlatLineLex.Defs`) says that instruction `i`, at
indentation depth `d`:
* takes the non-structured layout case `fillLines d (items (plain i))` (`shape`);
* has plain text `flatText ws`, its words joined by single spaces (`plain`);
* has at least one word, and every word is a nonempty run of `IsIdChar` (`ne`, `words`). Such
  a word contains no space, parenthesis, quote or `;`;
* fits the printer's margin **at its actual indentation**: `2 * d + (flatText ws).length ≤
  Wat.margin` (`width`).

**Layout** (`instrLines_flat`, `renderInstrs_flat`): such an instruction prints as exactly one
line, `⟨d, flatText ws⟩`. A body of such instructions renders as their lines in order, each
indented by `2 * d` spaces and ended by a newline.

**Lexing** (`lex_renderInstrs_flat`): the rendered body is a sequence of `OpTreeWaxLex` pieces
(spaces, words, newlines). They are well formed by `WF_append`, and `lex_pieces` lexes them. Its
lexer assumption is kept explicit: if the lexer reads whatever text `R` follows the body as
tokens `ts`, then it reads the body followed by `R` as the body's word atoms
`elemToks (flatAtoms ws is)`, followed by `ts`. The word atoms are `classify` of each word.

**Bracketing** (`trees_flatAtoms`): those atoms bracket as themselves in any context, by
`brackets_elems`.

**Two instantiations.** Both use the same words `straightWords`: `local.get x`, `t.const s`, and
the operator mnemonic.
* For every operator tree `e` (`flatAt_optree`) and every constant tree `c` (`flatAt_ctree`),
  each body instruction is `FlatAt d` for any `d ≤ 23`. Lines are at most 31 characters: a
  64-bit constant `i64.const` plus a spelling of at most 21 characters.
* The word atoms are the families' existing atoms: `waxBody t e` (`flatAtoms_optree`) and
  `c.srcToks` (`flatAtoms_ctree`).
* At the function-body depth `1` (`lex_renderInstrs_optree`, `lex_renderInstrs_ctree`), the
  rendered body lexes to exactly those atoms.

**Scope.** This covers body lines only. It says nothing about the module header, field layout,
the pre-layout passes (`expandChecked`, `declareRefs`, `Aliases.expand`), structured
instructions or lines that wrap. It does not claim `Source.module?` completeness or any
coverage of arbitrary Wax.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- A flat instruction prints as one line at its depth. -/
theorem instrLines_flat {d : Nat} {i : Target.TInstr} {ws : List String} (h : FlatAt d i ws) :
    Wat.instrLines d i = .ok [⟨d, flatText ws⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.instrLines_flat h

/-- A body of flat instructions renders as their lines, in order. -/
theorem renderInstrs_flat (d : Nat) (words : Target.TInstr → List String)
    (is : List Target.TInstr) (h : ∀ i ∈ is, FlatAt d i (words i)) :
    Wat.renderInstrs is d = .ok (String.join
      (is.map fun i => (⟨d, flatText (words i)⟩ : Wat.Line).render ++ "\n")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.renderInstrs_flat d words is h

/-- **Lexing.** The production lexer reads a rendered flat body as its word atoms, given that it
reads the following text `R` as `ts`. -/
theorem lex_renderInstrs_flat (d : Nat) (words : Target.TInstr → List String)
    (is : List Target.TInstr) (h : ∀ i ∈ is, FlatAt d i (words i)) {s : String}
    (hs : Wat.renderInstrs is d = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length,
      lexGo .core3 m (s.toList ++ R) = some (elemToks (flatAtoms words is) ++ ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.lex_renderInstrs_flat d words is h hs R ts M hR

/-- **Bracketing.** The word atoms bracket as themselves before any bracketable rest. -/
theorem trees_flatAtoms (words : Target.TInstr → List String) (is : List Target.TInstr)
    (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks (flatAtoms words is)).length,
      treesGo m (elemToks (flatAtoms words is) ++ R) = some (flatAtoms words is ++ zs, out) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.trees_flatAtoms words is R zs out M hR

/-- Operator-tree body instructions are flat at any depth up to 23. -/
theorem flatAt_optree (d : Nat) (hd : d ≤ 23) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∀ i ∈ e.tcode t, FlatAt d i (straightWords i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_optree d hd t e

/-- Constant-tree body instructions are flat at any depth up to 23. -/
theorem flatAt_ctree (d : Nat) (hd : d ≤ 23) {t : Silmaril.Wasm.IntType} (c : CTree t) :
    ∀ i ∈ c.tcode, FlatAt d i (straightWords i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_ctree d hd c

/-- The operator-tree word atoms are `OpTreeWaxLex`'s body atoms. -/
theorem flatAtoms_optree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    flatAtoms straightWords (e.tcode t) = waxBody t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAtoms_optree t e

/-- The constant-tree word atoms are the cursor's source atoms. -/
theorem flatAtoms_ctree {t : Silmaril.Wasm.IntType} (c : CTree t) :
    flatAtoms straightWords c.tcode = c.srcToks :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAtoms_ctree c

/-- An operator tree's rendered function body lexes to its body atoms. -/
theorem lex_renderInstrs_optree (t : Silmaril.Wasm.IntType) (e : OpTree) {s : String}
    (hs : Wat.renderInstrs (e.tcode t) 1 = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks (waxBody t e) ++ ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.lex_renderInstrs_optree t e hs R ts M hR

/-- A constant tree's rendered function body lexes to its source atoms. -/
theorem lex_renderInstrs_ctree {t : Silmaril.Wasm.IntType} (c : CTree t) {s : String}
    (hs : Wat.renderInstrs c.tcode 1 = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks c.srcToks ++ ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.lex_renderInstrs_ctree c hs R ts M hR

end Silmaril.Wasm.Wax.Full.Decompile.Param
