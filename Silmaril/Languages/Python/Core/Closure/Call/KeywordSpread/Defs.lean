module

public import Silmaril.Languages.Python.Core.Closure.Call.FixedKeywordCollector.Defs

/-! # Ordered merging of already evaluated call keywords

A source dictionary has already applied display replacement. Call merging
instead stops at the first overlap and keeps original keys, including
non-string keys, until all argument groups have been processed.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread

open Core.Module.Dictionary (Atom Argument)

inductive Mapping where
  | operand (value : Argument)
  | display (items : List (Argument × Argument))

/-- Adjacent explicit keywords form one group. Every value of a group
is evaluated before the group is merged with earlier keywords. -/
inductive Group where
  | explicit (items : List (String × Argument))
  | spread (mapping : Mapping)

structure Inputs where
  positionals : List Argument
  groups : List Group

abbrev Keywords := List (Atom × Value)

def merge (accumulated : Keywords) : Keywords → Except Atom Keywords
  | [] => .ok accumulated
  | entry :: rest =>
    if accumulated.any (fun kept => kept.1.equal entry.1) then .error entry.1
    else merge (accumulated ++ [entry]) rest

/-- The value rendered for the checked non-string-key diagnostics. Do not
pretend that unsupported objects have the same string conversion. -/
def diagnosticAtom? : Atom → Option Core.Text
  | .text value => some value
  | .scalar (.int value) => Core.Text.decimal? value
  | .scalar (.bool value) => some (Core.Text.ofString (if value then "True" else "False"))
  | .scalar .none => some (Core.Text.ofString "None")
  | _ => none

end Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread
