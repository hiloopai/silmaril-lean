import Silmaril.Parse.Html.Browser.Conformance.Defs

/-! Run every tree-construction case of the given `.dat` files and print one
verdict line per case plus a per-file summary (see README.md). -/

open Silmaril.Parse.Html.Browser Silmaril.Parse.Html.Browser.Conformance

def reasonKey : Unsupported → String
  | .encodingReplacement => "encoding-replacement"
  | .namedCharacterReference _ => "named-character-reference"
  | .processingInstruction => "processing-instruction"
  | .doctypeIdentifier => "doctype-identifier"
  | .rawText _ => "raw-text"
  | .foreignContent _ => "foreign-content"
  | .table => "table"
  | .select => "select"
  | .template => "template"
  | .frameset => "frameset"
  | .fragmentContext _ => "fragment-context"

def escape (s : String) : String :=
  s.foldl (fun acc c => if c == '\n' then acc ++ "\\n" else if c == '\t' then acc ++ "\\t" else acc.push c) ""

def main (args : List String) : IO UInt32 := do
  let mut mismatches := 0
  for path in args do
    let text ← IO.FS.readFile path
    let name := (System.FilePath.mk path).fileName.getD path
    let cases := parseDat text
    let mut idx := 0
    for c in cases do
      idx := idx + 1
      -- Scripting-dependent cases: only the scripting-off variant is in scope
      -- (no script execution); `#script-on` cases are counted as skipped.
      let verdict : String :=
        if c.scripting == some true then "skip script-on"
        else match c.run with
          | .pass =>
              -- Does the non-standard close-to-match repair give the same tree?
              match parseInputWith .closeToMatch c.context c.data with
              | .parsed d => if dump d == c.document then "pass" else "pass repair-sensitive"
              | _ => "pass repair-sensitive"
          | .unsupported r => "unsupported " ++ reasonKey r
          | .rejected => "rejected"
          | .mismatch actual => "MISMATCH\n  data: " ++ escape c.data ++ "\n  expected: " ++ escape c.document ++ "\n  actual:   " ++ escape actual
      if verdict.startsWith "MISMATCH" then mismatches := mismatches + 1
      IO.println s!"{name}#{idx} {verdict}"
  return if mismatches == 0 then 0 else 1
