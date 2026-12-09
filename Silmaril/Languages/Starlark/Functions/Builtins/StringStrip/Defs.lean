module

public import Silmaril.Languages.Starlark.Lists.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def stripChars (kind : StringStrip) (removable : Char → Bool) (chars : List Char) : List Char :=
  match kind with
  | .left => chars.dropWhile removable
  | .right => (chars.reverse.dropWhile removable).reverse
  | .both => ((chars.dropWhile removable).reverse.dropWhile removable).reverse

/-- The pinned Go wrapper selects whitespace for both omitted and empty
cutsets. A nonempty cutset tests scalar membership at the selected edges. -/
def stripText (kind : StringStrip) (receiver cutset : String) : String :=
  let removable := if cutset = "" then
    fun c => decide (IsSplitSpace c)
  else
    let members := cutset.toList
    fun c => members.contains c
  String.ofList (stripChars kind removable receiver.toList)

def stringStripQuery (kind : StringStrip) (receiver : String) :
    Option Lists.Value → Except Error Lists.Value
  | none => .ok (.string (stripText kind receiver ""))
  | some (.string cutset) => .ok (.string (stripText kind receiver cutset))
  | some value => .error (.stringStripCutsetType kind value)

def stringStripAt (kind : StringStrip) (receiver : String) (cutset : Option Lists.Value) :
    Meaning Lists.Value :=
  fromExcept (stringStripQuery kind receiver cutset)

end Silmaril.Languages.Starlark.Functions.Builtins
