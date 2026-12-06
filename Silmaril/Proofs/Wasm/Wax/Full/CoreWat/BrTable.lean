module

public import Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import all Init.Data.Repr

@[expose] public section

/-! # Kernel proofs for the `br_table` witness

* **Wax's named text**: the production lexer and `parseSupported?` are evaluated by the kernel;
  the canonical parser rejects the tree early (at `$t_0`) and `Source.module?` reads `brModule`.
* **Canonical tree**: `moduleSyntax? brModule = some canonTree` is evaluated by the kernel. The
  builder prints indices with `toString` on `Nat`, whose body (`Init.Data.Repr`) is hidden from
  `module` importers, hence `import all Init.Data.Repr` here.
* **Canonical parser rejects `canonTree`** (`parseCanonical_canon`): not by evaluation (the
  canonical parser reads numerals with core `String.toNat?`, a `Slice` fold the kernel does not
  reduce) but by a layered argument. `br_table 0 1 2` has no canonical case (`brTable_none`);
  `Option.bind` propagates `none` outward through `local.get 0`, the three folded blocks, the
  function field and `parseFields?`, whatever the numerals parse to.
* **Canonical text**: `WatProfile brModule` holds (`br_table` is a `Leaf`, `return` is
  `Nullary`), so `renderModule_exec_total` gives the rendered text and its exact lexical
  read-back. The text itself is pinned executably in `BrTable/Tests.lean`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.CoreWat.BrTable

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.CoreWat.BrTable

/-! ## Wax's named text -/

theorem lex_br :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 brWat = some brTree := by
  decide +kernel

theorem parseCanonical_br : (parseCanonical? brTree).isNone = true := by
  decide +kernel

theorem parse_br : parseSupported? brTree = some brModule := by
  rfl

/-! ## Canonical tree -/

theorem syntax_br : moduleSyntax? brModule = some canonTree := by
  decide +kernel

/-! ## The canonical parser rejects `canonTree` -/

/-- A folded token costs one unit of `parseInstructionsFuel?` and goes to `parseStructuredFuel?`
(production step, under any `CanonicalPolicy`). -/
theorem parseFuel_folded {p : CanonicalPolicy} (fuel : Nat) (a b : Text.SExp)
    (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1) (.cons a b :: rest) p =
      (parseStructuredFuel? fuel (.cons a b) p).bind fun s =>
        (parseInstructionsFuel? fuel rest p).map (s :: ·) := by
  simp [parseInstructionsFuel?, Option.map_eq_bind]

theorem parseStructured_block {p : CanonicalPolicy} (g : Nat) (hdr : Text.SExp)
    (toks : List Text.SExp) :
    parseStructuredFuel? (g + 1) (L (K "block" :: hdr :: toks)) p =
      (parseBlockHeader? hdr).bind fun bt =>
        (parseInstructionsFuel? g toks p).map (.block bt ·) := by
  unfold parseStructuredFuel?
  rw [toList?_listOf]
  simp [Option.map_eq_bind]

theorem parseNullary_brTable : parseNullary? "br_table" = none := by
  have h : (parseNullary? "br_table").isNone = true := by decide +kernel
  simpa using h

/-- `br_table` has no canonical case under any policy. -/
theorem brTable_none {p : CanonicalPolicy} (f : Nat) :
    parseInstructionsFuel? f [K "br_table", K "0", K "1", K "2"] p = none := by
  cases f with
  | zero => rfl
  | succ f =>
    simp [parseInstructionsFuel?, parseMemoryOp?, Text.Core.memOps, parseNullary_brTable]

theorem localGet_brTable_none {p : CanonicalPolicy} (f : Nat) :
    parseInstructionsFuel? f
      [K "local.get", K "0", K "br_table", K "0", K "1", K "2"] p = none := by
  cases f with
  | zero => rfl
  | succ f => simp [parseInstructionsFuel?, brTable_none]

/-- A folded block whose body never parses never parses. -/
theorem block_none {p : CanonicalPolicy} {hdr : Text.SExp} {toks : List Text.SExp}
    (h : ∀ g, parseInstructionsFuel? g toks p = none) (g : Nat) :
    parseStructuredFuel? g (L (K "block" :: hdr :: toks)) p = none := by
  cases g with
  | zero => rfl
  | succ g => rw [parseStructured_block, h g]; simp

/-- A sequence headed by a folded token that never parses never parses. -/
theorem folded_none {p : CanonicalPolicy} {a b : Text.SExp}
    (h : ∀ g, parseStructuredFuel? g (.cons a b) p = none) (rest : List Text.SExp) (f : Nat) :
    parseInstructionsFuel? f (.cons a b :: rest) p = none := by
  cases f with
  | zero => rfl
  | succ f => rw [parseFuel_folded, h f]; rfl

theorem block1_none {p : CanonicalPolicy} (g : Nat) :
    parseStructuredFuel? g canonBlock1 p = none :=
  block_none (fun f => localGet_brTable_none f) g

theorem block2_none {p : CanonicalPolicy} (g : Nat) :
    parseStructuredFuel? g canonBlock2 p = none :=
  block_none (folded_none (fun f => block1_none f) _) g

theorem block3_none {p : CanonicalPolicy} (g : Nat) :
    parseStructuredFuel? g canonBlock3 p = none :=
  block_none (folded_none (fun f => block2_none f) _) g

theorem body_none {p : CanonicalPolicy} :
    parseInstructions? [canonBlock3, K "i32.const", K "30"] p = none :=
  folded_none (fun f => block3_none f) _ _

theorem func_none {p : CanonicalPolicy} : parseFunction? canonFunc p = none := by
  unfold parseFunction?
  rw [canonFunc, toList?_listOf]
  simp [body_none]

/-- A `func` field that does not parse makes `parseFields?` fail, whatever the tail gives. -/
theorem parseFields_cons_func_none {p : CanonicalPolicy} {y : Text.SExp} {ys : List Text.SExp}
    (hy : ∃ zs, toList? y = some (.atom (.sym "func") :: zs)) (hf : parseFunction? y p = none) :
    parseFields? (y :: ys) p = none := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  cases parseFields? ys p with
  | none => rfl
  | some m => simp [hz, hf]

/-- A tail that does not parse makes `parseFields?` fail. -/
theorem parseFields_cons_none {p : CanonicalPolicy} {y : Text.SExp} {ys : List Text.SExp}
    (h : parseFields? ys p = none) : parseFields? (y :: ys) p = none := by
  simp [parseFields?, h]

/-- The canonical parser rejects `canonTree` under **every** policy (no `br_table` case). -/
theorem parseCanonical_canon_policy (p : CanonicalPolicy) :
    parseCanonicalWith? p canonTree = none := by
  have hy : ∃ zs, toList? canonFunc = some (.atom (.sym "func") :: zs) :=
    ⟨_, by unfold canonFunc; rw [toList?_listOf]⟩
  have hf := parseFields_cons_none (y := L [K "type", L [K "func", L [K "param", K "i32"],
    L [K "result", K "i32"]]]) (parseFields_cons_func_none (ys := [L [K "export",
      .atom (.str [115, 119]), L [K "func", K "0"]]]) hy (func_none (p := p)))
  unfold parseCanonicalWith? parseModule?
  rw [canonTree, toList?_listOf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [toList?_listOf]
  simp only [K, kw, Option.bind_some]
  rw [hf]
  rfl

/-- Legacy policy (the default). -/
theorem parseCanonical_canon : parseCanonical? canonTree = none :=
  parseCanonical_canon_policy {}

/-- The policy `parseSupported?` uses. -/
theorem parseCanonical_canon_extended : parseCanonicalWith? .extended canonTree = none :=
  parseCanonical_canon_policy .extended

theorem parseCanon_br : parseSupported? canonTree = some brModule := by
  unfold parseSupported?
  rw [parseCanonical_canon_extended]
  rfl

/-! ## Canonical text and the exact round trip -/

theorem profile_br : WatProfile brModule := by
  refine ⟨?_, by simp [brModule], by simp [brModule], by simp [brModule], by simp [brModule],
    ?_, by simp [brModule], by simp [brModule], ?_⟩
  · intro rt hrt
    simp only [brModule, List.mem_cons, List.not_mem_nil, or_false] at hrt
    subst hrt
    refine ⟨by simp [U32Len], fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact ⟨by simp [U32Len], by simp [U32Len], by simp [U32Len]⟩
  · intro f hf
    simp only [brModule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    refine ⟨⟨true, [], { params := [i32T], results := [i32T] }, rfl⟩, by simp [U32Len],
      fun i hi => ?_⟩
    change _ ∈ [_, _] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine .block .empty fun j hj => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · refine .block .empty fun k hk => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · refine .block .empty fun l hl => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact .leaf (.localGet _)
          · exact .leaf (.brTable _ _ (by simp [U32Len]))
        · exact .leaf (.intConst _ _)
        · exact .leaf (.nullary .return_)
      · exact .leaf (.intConst _ _)
      · exact .leaf (.nullary .return_)
    · exact .leaf (.intConst _ _)
  · intro e he
    simp only [brModule, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    decide

/-- The canonical text exists and the production lexer reproduces `canonTree` from it. -/
theorem canon_text : ∃ text, renderWatDocument? canonTree = some text ∧
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some canonTree := by
  obtain ⟨x, text, hx, ht, hlex⟩ := Wat.Total.renderModule_exec_total profile_br
  rw [syntax_br] at hx
  cases hx
  exact ⟨text, ht, hlex⟩

theorem canonicalReadback_br : canonicalReadback? brModule = some brModule := by
  obtain ⟨text, ht, hlex⟩ := canon_text
  simp [canonicalReadback?, syntax_br, ht, hlex, parseCanon_br]

/-! ## Fallback pins -/

theorem pin_defaultOnly :
    parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0"]) =
      some (pinModule [.localGet ⟨⟨0, by decide⟩⟩, .brTable [] (lbl 0)]) := by
  rfl

theorem pin_targetsThenInstr :
    parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0", K "1", K "i32.const",
        K "5", K "drop"]) =
      some (pinModule [.localGet ⟨⟨0, by decide⟩⟩, .brTable [lbl 0] (lbl 1),
        .intConst .i32 5, .drop]) := by
  rfl

theorem pin_missingDefault :
    (parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "i32.const", K "5"])).isNone
      = true := by
  decide +kernel

theorem pin_badDefault :
    (parseSupported? (pinTree [K "local.get", K "0", K "br_table", K "0",
      K "4294967296"])).isNone = true := by
  decide +kernel

end Silmaril.Proofs.Wasm.Wax.Full.CoreWat.BrTable
