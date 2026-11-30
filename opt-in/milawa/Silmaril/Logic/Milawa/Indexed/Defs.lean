module

public import Silmaril.Logic.Milawa.Admission.Defs
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Silmaril.Milawa

/-- Insert from right to left, so a repeated name retains its first source entry. -/
def indexArities (table : ArityTable) : Std.HashMap String Nat :=
  table.foldr (fun (name, count) index => index.insert name count) {}

def indexedArity (index : Std.HashMap String Nat) (name : String) (count : Nat) : Bool :=
  index[name]? == some count

def Appeal.checkIndexed (ctx : Context) : Appeal → Bool :=
  checkWithArity ctx (indexedArity (indexArities ctx.arities))

def Appeal.checkListIndexed (ctx : Context) : List Appeal → Bool :=
  checkListWithArity ctx (indexedArity (indexArities ctx.arities))

/-- Each proof invocation builds its index from exactly the context it checks in. -/
def Admission.Event.admitIndexed (event : Admission.Event) (state : Admission.State) :
    Except String Admission.State :=
  event.admitWith state Appeal.checkIndexed Appeal.checkListIndexed

end Silmaril.Milawa
