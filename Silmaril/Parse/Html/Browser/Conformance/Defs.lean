module

public import Silmaril.Parse.Html.Browser.Defs

/-!
# The html5lib tree-construction format

Conformance fixtures for browser HTML parsing are the html5lib tree-construction
`.dat` files, maintained since 2026 in web-platform-tests under
`html/syntax/parsing/resources/`. This module renders a `Browser.Document` in
their `#document` format and reads the `.dat` files, so that a fixture's
expected text can be compared with this parser's output verbatim.

The format: one line per node, `| ` then two spaces per depth; elements as
`<name>` with their attributes on the following lines one level deeper, sorted
by name, as `name="value"`; text as `"data"`; comments as `<!-- data -->`;
DOCTYPEs as `<!DOCTYPE name>` (identifiers follow when either is non-empty).
-/

@[expose] public section

namespace Silmaril.Parse.Html.Browser.Conformance

def indent (depth : Nat) : String := "| " ++ String.ofList (List.replicate (2 * depth) ' ')

def insertSorted (a : String × String) : List (String × String) → List (String × String)
  | [] => [a]
  | b :: rest => if a.1 < b.1 then a :: b :: rest else b :: insertSorted a rest

def sortAttributes (as : List (String × String)) : List (String × String) :=
  as.foldr insertSorted []

def dumpNode (depth : Nat) : Node → List String
  | .element n as kids =>
      (indent depth ++ "<" ++ n ++ ">") ::
        ((sortAttributes as).map fun (k, v) => indent (depth + 1) ++ k ++ "=\"" ++ v ++ "\"") ++
        kids.flatMap (dumpNode (depth + 1))
  | .text d => [indent depth ++ "\"" ++ d ++ "\""]
  | .comment d => [indent depth ++ "<!-- " ++ d ++ " -->"]
  | .doctype n p s =>
      if p.isEmpty && s.isEmpty then [indent depth ++ "<!DOCTYPE " ++ n ++ ">"]
      else [indent depth ++ "<!DOCTYPE " ++ n ++ " \"" ++ p ++ "\" \"" ++ s ++ "\">"]

/-- The `#document` section for a parsed document or fragment. -/
def dump (d : Document) : String := "\n".intercalate (d.children.flatMap (dumpNode 0))

/-- One tree-construction test. -/
structure Case where
  data : String
  /-- `#document-fragment`: the context element, `"svg path"` style for foreign ones. -/
  fragment : Option String := none
  /-- `#script-on` / `#script-off`, when the test depends on scripting. -/
  scripting : Option Bool := none
  document : String
  deriving Repr

def Case.context (c : Case) : InputContext :=
  match c.fragment with
  | some ctx => .fragment ctx
  | none => .document

/-- The verdict for one case. -/
inductive Verdict where
  | pass
  | unsupported (reason : Unsupported)
  | rejected
  /-- Output that differs from the fixture: a bug in the supported subset. -/
  | mismatch (actual : String)
  deriving Repr

def Case.run (c : Case) : Verdict :=
  match parseInput c.context c.data with
  | .parsed d => if dump d == c.document then .pass else .mismatch (dump d)
  | .unsupported r => .unsupported r
  | .rejected _ => .rejected

/-- Split a `.dat` file into cases. Sections start with `#name` lines; a case's
`#document` section runs to the blank line before the next `#data`. -/
def parseDat (text : String) : List Case :=
  let blocks := ("\n" ++ text).splitOn "\n#data\n" |>.drop 1
  blocks.filterMap fun block =>
    let sections := ("#data\n" ++ block).splitOn "\n#"
    let get (name : String) : Option String :=
      sections.findSome? fun sec =>
        let sec := if sec.startsWith "#" then (sec.drop 1).toString else sec
        if sec.startsWith (name ++ "\n") then some ((sec.drop (name.length + 1)).toString)
        else if sec == name then some "" else none
    let strip (s : String) : String :=
      if s.endsWith "\n" then (s.dropEnd 1).toString else s
    match get "data", get "document" with
    | some data, some doc =>
        some { data, document := strip (strip doc),
               fragment := (get "document-fragment").map fun f => (strip f).trimAscii.toString,
               scripting :=
                 if sections.any (· == "script-on") || sections.any (·.startsWith "script-on\n") then some true
                 else if sections.any (· == "script-off") || sections.any (·.startsWith "script-off\n") then some false
                 else none }
    | _, _ => none

end Silmaril.Parse.Html.Browser.Conformance
