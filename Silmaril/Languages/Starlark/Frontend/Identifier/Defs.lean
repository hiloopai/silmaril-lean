module

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend

/-- Identifier policy only. `pinnedGo` admits the pinned Go scanner's
ordinary ASCII names without enabling additional syntax or host facilities. -/
inductive IdentifierProfile where
  | legacy
  | pinnedGo
  deriving DecidableEq, Repr

def IdentifierProfile.reserves (profile : IdentifierProfile) (name : String) : Bool :=
  ["as", "async", "await", "class", "del", "except", "finally", "from", "global",
   "import", "is", "nonlocal", "raise", "try", "while", "with", "yield"].contains name ||
  (match profile with
    | .legacy => ["assert"].contains name
    | .pinnedGo => false)

def identifierKeywords : List String :=
  ["and", "break", "continue", "def", "elif", "else", "for", "if", "in", "lambda",
   "load", "not", "or", "pass", "return"]

def asciiNameStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- Check ASCII identifier spellings, including a load's quoted export name. -/
def isAsciiIdentifierWith (profile : IdentifierProfile) (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest =>
    asciiNameStart first && rest.all (fun c => asciiNameStart c || c.isDigit) &&
      !profile.reserves name && !identifierKeywords.contains name

/-- The legacy ASCII identifier policy. -/
def isAsciiIdentifier (name : String) : Bool := isAsciiIdentifierWith .legacy name

end Silmaril.Languages.Starlark.Frontend
