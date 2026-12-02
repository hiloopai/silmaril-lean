module

public import Silmaril.Logic.Milawa.Level1.Defs

@[expose] public section

namespace Silmaril.Milawa.Level5

def call (name : String) (args : List Term) : Term :=
  .call name (Arguments.ofList args)

def truth : Term := .quote .truth

def nil : Term := .quote .nil

def literal (term : Term) : Formula := .pnot (.pequal term nil)

def equation (name : String) (a b : Term) : Formula :=
  .pequal (call name [a, b]) truth

def withDisjunct (p : Option Formula) (f : Formula) : Formula :=
  match p with
  | none => f
  | some p => .por p f

def clause (head : Term) (tail : List Term) : Formula :=
  Level1.disjoin (literal head) (tail.map literal)

end Silmaril.Milawa.Level5
