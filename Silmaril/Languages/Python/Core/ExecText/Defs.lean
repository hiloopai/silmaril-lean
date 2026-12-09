module

public import Silmaril.Languages.Python.Core.EvalText.Defs
public import Silmaril.Languages.Python.Core.Module.Dictionary.Defs

/-! # Stock exec text with explicit globals

The profile accepts blank lines, pass, simple assignments, empty
class declarations, and assertions on a class's module name.
Check the entire text before executing the suite.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.ExecText

open Silmaril.Languages.Python.Core.Module

inductive Source where
  | integer (value : Nat)
  | name (value : String)
  deriving DecidableEq, Repr

structure Assignment where
  target : Text
  source : Source
  deriving DecidableEq, Repr

def reserved : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break",
    "class", "continue", "def", "del", "elif", "else", "except", "finally",
    "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal",
    "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "__debug__"]

def name? (value : String) : Option String := do
  let first :: rest := value.toList | none
  let start := fun (c : Char) => c.isAlpha || c == '_'
  if start first && rest.all (fun c => start c || c.isDigit) && !reserved.contains value then
    some value
  else none

inductive Statement where
  | assign (assignment : Assignment)
  | emptyClass (name : String)
  | assertModule (name : String) (expected : Text)
  deriving DecidableEq, Repr

def emptyClass? (line : String) : Option Statement := do
  let [header, body] := line.splitOn ":" | none
  unless body.trimAscii.toString == "pass" do none
  let name ← name? ((header.drop 6).toString.trimAscii.toString)
  return .emptyClass name

def assertModule? (line : String) : Option Statement := do
  let [left, right] := (line.drop 7).toString.splitOn "==" | none
  let [name, field] := left.trimAscii.toString.splitOn "." | none
  unless field == "__module__" do none
  let name ← name? name
  let quote :: rest := right.trimAscii.toString.toList | none
  unless quote == '"' || quote == '\'' do none
  let endQuote :: reversed := rest.reverse | none
  unless endQuote == quote && reversed.all (fun ch => ch != quote && ch != '\\' && ch != '\t') do none
  return .assertModule name (Text.ofString (String.ofList reversed.reverse))

def line? (line : String) : Option (Option Statement) := do
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then return none
  if line.startsWith " " || line.startsWith "\t" then none
  else if trimmed == "pass" then some none
  else if trimmed.startsWith "class " then (emptyClass? trimmed).map some
  else if trimmed.startsWith "assert " then (assertModule? trimmed).map some
  else
    let [lhs, rhs] := trimmed.splitOn "=" | none
    let target ← name? lhs.trimAscii.toString
    let value := rhs.trimAscii.toString
    let source ← match EvalText.check (Text.ofString value) with
      | some (.integer number) => some (.integer number)
      | _ => (name? value).map .name
    return some (.assign ⟨Text.ofString target, source⟩)

/-- Restrict lexical input to printable ASCII, tab and newline. None means
the text is outside the profile, with no claim about Python syntax errors. -/
def check (source : Text) : Option (List Statement) := do
  unless source.points.all (fun point => point == 9 || point == 10 || (32 ≤ point && point ≤ 126)) do
    none
  let input := String.ofList (source.points.map (fun point => Char.ofNat point.toNat))
  let lines ← (input.splitOn "\n").mapM line?
  return lines.filterMap id

def Assignment.read (lookup : Text → Option Dictionary.NamespaceValue) :
    Assignment → Option Dictionary.NamespaceValue
  | ⟨_, .integer number⟩ => some (.atom (.int (Int.ofNat number)))
  | ⟨_, .name name⟩ => lookup (Text.ofString name)

end Silmaril.Languages.Python.Core.ExecText
