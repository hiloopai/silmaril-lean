module

public import Silmaril.Logic.Lem.Development.Examples.Thms
public import Silmaril.Logic.Lem.Development.Targets.Certificates

/-! # Link a file over a resolved import with two permitted implementations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Linked

def registry : Elaboration.Registry :=
  [("A", {exports := .mk ["A"] [("input", ["A", "input"])] [], requires := []})]

def sources : Elaboration.Sources :=
  [("b.lem", "import A\nval x : bool\nlet x = A.input false\nassert p : A.input false\nassert q : x")]

/-- The two claims are read from the file. The assumption is satisfiable
and the conclusion fails if the assumption is removed. -/
def Claims {fs} (d : Elaboration.Build .hol registry Open.imports fs) : Prop :=
  let S := linked d pinned Open.imported
  ∃ p q, named d ["B", "p"] = some p ∧ named d ["B", "q"] = some q ∧
    (plain.room S).Entails {p} q ∧ (∃ M : S.Model, p.holds M.val) ∧ ¬ (plain.room S).Entails ∅ q

end Silmaril.Logic.Lem.Development.Examples.Linked
