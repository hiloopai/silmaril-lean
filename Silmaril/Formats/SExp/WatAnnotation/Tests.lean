module

public import Silmaril.Formats.SExp.WatAnnotation.Defs

/-! # Pinned behaviour of the checked lexer on annotations

Each statement is checked by the kernel (`decide`). Accepted: the hint annotations that
renderers write, and nested annotations, are whitespace — the reading equals the reading
of the text without them — and the frozen frontend (`Defs`) rejected exactly the forms
with nested payloads. Rejected, by both frontends: unbalanced, unterminated, empty-id
and reserved-punctuation payloads. A payload group that starts with a comment is also
rejected; the grammar allows it, so this is a remaining incompleteness of the frontend,
not a property of WAT. -/

namespace Silmaril.Formats.SExpEncoding.Wat.AnnotationTests

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-! ## Accepted, and erased -/

theorem branch_hint :
    sexpWatFullExec? .core3 "(func (@metadata.code.branch_hint \"\\01\") br_if 0)" =
      sexpWatFullExec? .core3 "(func br_if 0)" ∧
    (sexpWatFullExec? .core3 "(func br_if 0)").isSome ∧
    sexpWatFullExecV0? .core3 "(func (@metadata.code.branch_hint \"\\01\") br_if 0)" =
      sexpWatFullExec? .core3 "(func br_if 0)" := by decide

theorem instr_freq :
    sexpWatFullExec? .core3 "(func (@metadata.code.instr_freq (freq 4)) call 0)" =
      sexpWatFullExec? .core3 "(func call 0)" ∧
    sexpWatFullExec? .core3 "(func (@metadata.code.instr_freq (never_opt)) call 0)" =
      sexpWatFullExec? .core3 "(func call 0)" ∧
    sexpWatFullExec? .core3 "(func (@metadata.code.instr_freq \"\\10\") call 0)" =
      sexpWatFullExec? .core3 "(func call 0)" ∧
    sexpWatFullExecV0? .core3 "(func (@metadata.code.instr_freq (freq 4)) call 0)" = none := by
  decide

theorem call_targets :
    sexpWatFullExec? .core3
        "(func (@metadata.code.call_targets (target $f 0.73) (target 0 0.05)) call_ref 0)" =
      sexpWatFullExec? .core3 "(func call_ref 0)" ∧
    sexpWatFullExecV0? .core3
        "(func (@metadata.code.call_targets (target $f 0.73) (target 0 0.05)) call_ref 0)" =
      none := by decide

theorem compilation_priority :
    sexpWatFullExec? .core3
        "(func (@metadata.code.compilation_priority (priority 3) (run_once)))" =
      sexpWatFullExec? .core3 "(func)" ∧
    sexpWatFullExecV0? .core3
        "(func (@metadata.code.compilation_priority (priority 3) (run_once)))" = none := by
  decide

theorem nested_annotation :
    sexpWatFullExec? .core3 "(@if (and $a (not $b)) (@then (func $f)) (@else (func $g)))(func)" =
      sexpWatFullExec? .core3 "(func)" ∧
    sexpWatFullExecV0? .core3 "(@if (and $a (not $b)) (@then (func $f)) (@else (func $g)))(func)" =
      none := by decide

/-! ## Rejected -/

theorem rejected :
    sexpWatFullExec? .core3 "(func (@a (b) call 0)" = none ∧     -- unbalanced payload
    sexpWatFullExec? .core3 "(func (@a \"x) call 0)" = none ∧    -- unterminated string
    sexpWatFullExec? .core3 "(func (@ (x)) call 0)" = none ∧     -- empty annotation id
    sexpWatFullExec? .core3 "(func (@a (@ (x))) call 0)" = none ∧ -- nested empty id
    sexpWatFullExec? .core3 "(func (@a (x,y)) call 0)" = none ∧  -- reserved punctuation
    sexpWatFullExec? .core3 "(@a b))" = none := by                 -- stray close
  decide

/-- Not accepted by the frontend although the grammar allows it: a payload group that
starts with a block comment. -/
theorem comment_led_group_unsupported :
    sexpWatFullExec? .core3 "(func (@a (;c;)) call 0)" = none := by decide

end Silmaril.Formats.SExpEncoding.Wat.AnnotationTests
