module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

mutual
  /-- The stored width of a type. A pointer occupies one cell independently
  of the width and allocation denominator of its pointee. -/
  def LayoutType.width : LayoutType Γ → LayoutWidth Γ
    | .plain ty => .sizeOf ty
    | .owned .. | .unique .. | .shared .. => .cells 1
    | .product fields => fields.width

  def LayoutTypes.width : LayoutTypes Γ → LayoutWidth Γ
    | .nil => .cells 0
    | .cons ty fields => .add ty.width fields.width
end

def LayoutTypes.Nonempty : LayoutTypes Γ → Prop
  | .nil => False
  | .cons .. => True

/-- A product and all its fields use the same pointer constructor. -/
inductive LayoutProductMode (Γ : List VarSort) where
  | owned : LayoutWidth Γ → LayoutProductMode Γ
  | unique : LftTerm Γ → LayoutProductMode Γ
  | shared : LftTerm Γ → LayoutProductMode Γ

def LayoutProductMode.pointer (mode : LayoutProductMode Γ) (ty : LayoutType Γ) : LayoutType Γ :=
  match mode with
  | .owned allocation => .owned allocation ty
  | .unique κ => .unique κ ty
  | .shared κ => .shared κ ty

def LayoutProductMode.whole (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) : LayoutResource Γ :=
  .hastyLayout base (mode.pointer (.product fields))

/-- Successive fields keep the same base and advance by the preceding
field's width. A zero-width field leaves the offset unchanged. -/
def LayoutTypes.places (fields : LayoutTypes Γ) (base : Path Γ) (offset : LayoutWidth Γ) :
    List (LayoutPath Γ × LayoutType Γ) :=
  match fields with
  | .nil => []
  | .cons ty rest => (⟨base, some offset⟩, ty) :: rest.places base (.add offset ty.width)

def LayoutProductMode.fieldsFrom (mode : LayoutProductMode Γ) (base : Path Γ)
    (fields : LayoutTypes Γ) (offset : LayoutWidth Γ) : LayoutResources Γ :=
  (fields.places base offset).map fun (path, ty) => .hastyLayout path (mode.pointer ty)

def LayoutProductMode.fields (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) : LayoutResources Γ :=
  mode.fieldsFrom base.base fields (base.offset.getD (.cells 0))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
