module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- The two directed assumptions in the premise of F-equalize. -/
def Edges.equalized (E : Edges Γ) (child parent : LftTerm Γ) : Edges Γ :=
  (child, parent) :: (parent, child) :: E

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
