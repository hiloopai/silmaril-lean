module

public import Silmaril.Cli.Jq.JsonCodec.Defs
public import Silmaril.Cli.Jq.Thms

/-!
# Reference `Lean.Json` codec: laws and CLI institution corollaries

PROVED (standard axioms):

* **Backend carrier & truthiness laws**: `mkBackend_val`, `mkBackend_isFalsy_*`.
* **RFC 7464 `--seq` laws**: `parseSeqValues_empty`, `parseSeqRecord_empty`,
  `slurpSeqEvents_empty`, `slurpSeqEvents_preserves_error_and_slurps`.
* **Streaming JSON (`--stream` / `--stream-errors`) laws**: `pathOfStack_nil`,
  `streamErrEvent_false`, `streamErrEvent_true`, `parseStreamChars_empty`,
  `parseStreamSeqValues_empty`.
* **Input & output structural laws**: `splitRawLines_empty`, `slurpEvents_empty`,
  `slurpEvents_parseError`, `renderJson_null`, `renderJson_bool_true`,
  `renderJson_bool_false`, `renderJson_empty_arr`, `renderJson_empty_obj`.
* **CLI institution transfer**: `mkBackend_spec_le_lift_cmd`, `mkBackend_spec_le_lift_stdin`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Cli.Jq.JsonCodec

open Silmaril.Cli
open Silmaril.Cli.Jq
open Silmaril.Cli.Institution (Level)

/-! ## Backend carrier and truthiness laws -/

theorem mkBackend_val (E : QueryEngine) : (mkBackend E).Val = Lean.Json := rfl

theorem mkBackend_isFalsy_null (E : QueryEngine) : (mkBackend E).isFalsy .null = true := rfl
theorem mkBackend_isFalsy_false (E : QueryEngine) : (mkBackend E).isFalsy (.bool false) = true := rfl
theorem mkBackend_isFalsy_true (E : QueryEngine) : (mkBackend E).isFalsy (.bool true) = false := rfl
theorem mkBackend_isFalsy_num (E : QueryEngine) (n : Lean.JsonNumber) :
    (mkBackend E).isFalsy (.num n) = false := rfl
theorem mkBackend_isFalsy_str (E : QueryEngine) (s : String) :
    (mkBackend E).isFalsy (.str s) = false := rfl
theorem mkBackend_isFalsy_arr (E : QueryEngine) (a : Array Lean.Json) :
    (mkBackend E).isFalsy (.arr a) = false := rfl
theorem mkBackend_isFalsy_obj (E : QueryEngine) (o : Std.TreeMap.Raw String Lean.Json compare) :
    (mkBackend E).isFalsy (.obj o) = false := rfl

/-! ## Raw lines and slurp laws -/

theorem splitRawLines_empty : splitRawLines "" = [] := rfl

theorem slurpEvents_empty : slurpEvents [] = [.value (.arr #[])] := rfl

theorem slurpEvents_parseError (msg : String) (rest : List (InputEvent Lean.Json)) :
    slurpEvents (.parseError msg :: rest) = [.parseError msg] := rfl

/-! ## RFC 7464 `--seq` laws -/

theorem parseSeqValues_empty :
    parseSeqValues "" = [.parseError "Unfinished abandoned text at EOF"] := rfl

theorem parseSeqRecord_empty : parseSeqRecord [] = [] := rfl

theorem slurpSeqEvents_empty : slurpSeqEvents [] = [.value (.arr #[])] := rfl

theorem slurpSeqEvents_preserves_error_and_slurps (msg : String) (v : Lean.Json) :
    slurpSeqEvents [.parseError msg, .value v] = [.parseError msg, .value (.arr #[v])] := rfl

/-! ## Streaming JSON (`--stream` / `--stream-errors`) laws -/

theorem pathOfStack_nil : pathOfStack [] = .arr #[] := rfl

theorem streamErrEvent_false (stack : List StreamFrame) (msg : String) :
    streamErrEvent false stack msg = .parseError msg := rfl

theorem streamErrEvent_true (stack : List StreamFrame) (msg : String) :
    streamErrEvent true stack msg = .value (.arr #[.str msg, pathOfStack stack]) := rfl

theorem parseStreamChars_empty (se seqRec : Bool) :
    parseStreamChars se seqRec [] = [] := rfl

theorem parseStreamSeqValues_empty (se : Bool) :
    parseStreamSeqValues se "" = [.parseError "Unfinished abandoned text at EOF"] := rfl

/-! ## Output rendering structural laws -/

theorem renderJson_null (indent : IndentMode) (asciiOnly : Bool) :
    renderJson indent asciiOnly .null = "null" := rfl

theorem renderJson_bool_true (indent : IndentMode) (asciiOnly : Bool) :
    renderJson indent asciiOnly (.bool true) = "true" := rfl

theorem renderJson_bool_false (indent : IndentMode) (asciiOnly : Bool) :
    renderJson indent asciiOnly (.bool false) = "false" := rfl

theorem renderJson_empty_arr (indent : IndentMode) (asciiOnly : Bool) :
    renderJson indent asciiOnly (.arr #[]) = "[]" := rfl

theorem renderJson_empty_obj (indent : IndentMode) (asciiOnly : Bool) :
    renderJson indent asciiOnly (.obj ∅) = "{}" := rfl

/-! ## CLI institution level transfers -/

theorem mkBackend_spec_le_lift_cmd (E : QueryEngine) (tty : TtyCtx) (conv : PathConv) :
    spec (mkBackend E) tty conv Dom.all ≤ Level.lift (cmd (mkBackend E) tty) :=
  spec_le_lift_cmd (mkBackend E) tty conv

theorem mkBackend_spec_le_lift_stdin (E : QueryEngine) (tty : TtyCtx) (conv : PathConv) :
    spec (mkBackend E) tty conv Dom.stdin ≤ Level.lift (stdin (mkBackend E) tty) :=
  spec_le_lift_stdin (mkBackend E) tty conv

end Silmaril.Cli.Jq.JsonCodec
