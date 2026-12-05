module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Staged

open Silmaril.Logic.Smt

abbrev Compiled {n : Nat} (x : Fixed n) := CatSmt.Staged.Ordinary.Compiled Cat.RC11.program
  (declarations n) (catInputs x)

def compile {n : Nat} (x : Fixed n) : Except CatSmt.Staged.Ordinary.Error (Compiled x) :=
  CatSmt.Staged.Ordinary.compile Cat.RC11.program (declarations n) (catInputs x)
    (CatSmt.Staged.Ordinary.numbered "cat")

def localTerms {n : Nat} (x : Fixed n) : List Term := ranges n ++ baseTerms x

/-- Add the staged CAT definitions and checks; selector and clock declarations
and the base witness clauses are unchanged. -/
def script {n : Nat} (x : Fixed n) (c : Compiled x) : Script :=
  CatSmt.script c.trace.final.decls (localTerms x ++ (c.trace.final.definitions ++ c.trace.checks))

end Silmaril.Cerberus.Bmc.WitnessSmt.Staged
