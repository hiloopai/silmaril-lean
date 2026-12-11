module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs

/-! # Correspondence with the production section of Lem's parser.mly

A proposed partition must cover the original text exactly. The pinned
format uses spaces between RHS symbols and unnested action blocks. This
certificate retains the action text without interpreting OCaml.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate

/-- Occurrence of a numbered reduction in a witness forest. -/
def Witness.Uses : Witness → Nat → Prop
  | .nil, _ => False
  | .shift ws, n => ws.Uses n
  | .reduce m children ws, n => n = m ∨ children.Uses n ∨ ws.Uses n

/-- Upper bound on the numbers that can occur in a successful file. -/
def FileRule (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 376 ∧ n ≠ 59 ∧ n ≠ 60 ∧ (n < 362 ∨ 366 < n)

/-- One instance of the production, with grammatical operands and
a defined Surface action on its complete token interval. -/
def Reduction (ts : Array Lexer.Token) (n : Nat) (p : Production) : Prop :=
  ∃ i j args v, i ≤ j ∧ j ≤ ts.size ∧ Builds grammar ts p.2 i args j ∧
    applyAction n (extent ts i j) args = some v

namespace Mly

def whitespace (s : String) : Bool :=
  s.toList.all fun c => c == ' ' || c == '\n' || c == '\t'

def identifier (s : String) : Bool :=
  s.toList.head?.any Char.isAlpha && s.toList.all fun c => c.isAlphanum || c == '_'

/-- Exclude inner braces, escapes, comments and an unclosed quote. These
restrictions apply only inside the production section of the pin. -/
def bodyOK : Bool → List Char → Bool
  | quoted, [] => !quoted
  | quoted, '"' :: xs => bodyOK (!quoted) xs
  | _, '{' :: _ | _, '}' :: _ | _, '\\' :: _ | _, '\'' :: _
  | _, '*' :: _ | _, '%' :: _ => false
  | quoted, _ :: xs => bodyOK quoted xs

def noSeparator : List Char → Bool
  | [] => true
  | '%' :: '%' :: _ => false
  | _ :: xs => noSeparator xs

structure Alternative where
  beforeBar : String
  afterBar : String
  rhs : List String
  beforeAction : String
  action : String

def Alternative.valid (a : Alternative) : Bool :=
  whitespace a.beforeBar && whitespace a.afterBar && a.rhs.all identifier &&
    whitespace a.beforeAction && bodyOK false a.action.toList

/-- Right fold so that literal concatenations reduce in the kernel. -/
def concat (xs : List String) : String := xs.foldr (· ++ ·) ""

def Alternative.text (a : Alternative) : String :=
  a.beforeBar ++ "|" ++ a.afterBar ++ concat (a.rhs.intersperse " ") ++
    a.beforeAction ++ "{" ++ a.action ++ "}"

structure Group where
  beforeName : String
  lhs : String
  beforeColon : String
  alternatives : List Alternative

def Group.valid (p : Group) : Bool :=
  whitespace p.beforeName && identifier p.lhs && p.lhs.toList.head?.any Char.isLower &&
    whitespace p.beforeColon && !p.alternatives.isEmpty && p.alternatives.all Alternative.valid

def Group.text (p : Group) : String :=
  p.beforeName ++ p.lhs ++ p.beforeColon ++ ":" ++ concat (p.alternatives.map Alternative.text)

def Group.rows (p : Group) : List (Production × String) :=
  p.alternatives.map fun a => ((p.lhs, a.rhs), a.action)

structure Document where
  beforeStart : String
  afterStart : String
  groups : List Group
  trailing : String

def Document.header (d : Document) : String :=
  d.beforeStart ++ "\n%start file\n" ++ d.afterStart

def Document.text (d : Document) : String :=
  d.header ++ "\n%%\n" ++ concat (d.groups.map Group.text) ++ d.trailing

def Document.rows (d : Document) : List (Production × String) :=
  d.groups.flatMap Group.rows

/-- The header is opaque except for the start line and first section
delimiter. All RHS lists and source actions occur in document order. -/
structure Records (d : Document) (source : String) : Prop where
  first : noSeparator d.header.toList = true
  trailing : whitespace d.trailing = true
  groups : d.groups.all Group.valid = true
  exactText : d.text = source
  numbered : (d.rows.map Prod.fst).toArray = grammar

/-- Read the action accompanying any numbered production from a checked
partition. Index zero in the row array corresponds to production one. -/
theorem Records.rule_iff {d source p i} (h : Records d source) :
    rule? grammar (i+1) = some p ↔ ∃ body, d.rows[i]? = some (p, body) := by
  simp only [← h.numbered, rule?, List.getElem?_toArray, List.getElem?_map]
  cases d.rows[i]? <;> simp [Prod.ext_iff]

end Mly
end Silmaril.Logic.Lem.Surface.Parser.Certificate
