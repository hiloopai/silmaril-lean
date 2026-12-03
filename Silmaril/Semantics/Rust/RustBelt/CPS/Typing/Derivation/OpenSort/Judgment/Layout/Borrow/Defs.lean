module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- Borrow the cells while retaining the original denominator in the blocked owner. -/
def layoutBorrowOutput (path : LayoutPath Γ) (allocation : LayoutWidth Γ)
    (ty : LayoutType Γ) (κ : LftTerm Γ) : LayoutResources Γ :=
  [.hastyLayout path (.unique κ ty), .blockedLayout path κ (.owned allocation ty)]

/-- The unique long view is available again on death of the short lifetime. -/
def layoutUniqueReborrowOutput (path : LayoutPath Γ) (ty : LayoutType Γ)
    (long short : LftTerm Γ) : LayoutResources Γ :=
  [.hastyLayout path (.unique short ty), .blockedLayout path short (.unique long ty)]

/-- The frozen shared rule records the blocked entry at the original lifetime. -/
def layoutSharedReborrowOutput (path : LayoutPath Γ) (ty : LayoutType Γ)
    (long short : LftTerm Γ) : LayoutResources Γ :=
  [.hastyLayout path (.shared short ty), .blockedLayout path long (.shared long ty)]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
