module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

mutual
  /-- Full type conversion for the represented layout structure. The
  allocation denominator is fixed and a unique pointee is invariant. -/
  inductive LayoutSubtype (E : Edges Γ) (L : LocalLifetimes Γ) : LayoutType Γ → LayoutType Γ → Prop where
    | refl (ty) : LayoutSubtype E L ty ty
    | trans {a b c} : LayoutSubtype E L a b → LayoutSubtype E L b c → LayoutSubtype E L a c
    | owned (allocation : LayoutWidth Γ) {a b} : LayoutSubtype E L a b →
        LayoutSubtype E L (.owned allocation a) (.owned allocation b)
    | shared {long short : LftTerm Γ} {a b} :
        LifetimeIncl E L short long → LayoutSubtype E L a b →
        LayoutSubtype E L (.shared long a) (.shared short b)
    | unique {long short : LftTerm Γ} {a b} :
        LifetimeIncl E L short long → LayoutSubtype E L a b → LayoutSubtype E L b a →
        LayoutSubtype E L (.unique long a) (.unique short b)
    | product {a b} : LayoutSubtypes E L a b → LayoutSubtype E L (.product a) (.product b)

  inductive LayoutSubtypes (E : Edges Γ) (L : LocalLifetimes Γ) : LayoutTypes Γ → LayoutTypes Γ → Prop where
    | nil : LayoutSubtypes E L .nil .nil
    | cons {a b left right} : LayoutSubtype E L a b → LayoutSubtypes E L left right →
        LayoutSubtypes E L (.cons a left) (.cons b right)
end

mutual
  /-- Structural Copy evidence with stable substitution under arbitrary
  valuation of the types contained beneath a shared reference. -/
  inductive LayoutCopy : LayoutType Γ → Prop where
    | integer : LayoutCopy (.plain .integer)
    | boolean : LayoutCopy (.plain .boolean)
    | uninit (width : Nat) : LayoutCopy (.plain (.uninit width))
    | function {m n : Nat} (args : Types (lfts Γ m) n) (result : Ty (lfts Γ m))
        (declared : Edges (.lft :: lfts Γ m)) : LayoutCopy (.plain (.function m args result declared))
    | shared (κ : LftTerm Γ) (ty : LayoutType Γ) : LayoutCopy (.shared κ ty)
    | product {fields} : LayoutCopies fields → LayoutCopy (.product fields)

  inductive LayoutCopies : LayoutTypes Γ → Prop where
    | nil : LayoutCopies .nil
    | cons {ty fields} : LayoutCopy ty → LayoutCopies fields → LayoutCopies (.cons ty fields)
end

/-- Recognize a hasty entry and its packed type at one source path.
The rendered entry can use either layout or ordinary sorted syntax. -/
inductive LayoutHasty : LayoutPath Γ → LayoutType Γ → LayoutResource Γ → Prop where
  | layout (p : LayoutPath Γ) (ty : LayoutType Γ) : LayoutHasty p ty (.hastyLayout p ty)
  | plain (p : LayoutPath Γ) (ty : Ty Γ) : LayoutHasty p (.plain ty) (.hasty p ty)
  | root (p : Path Γ) (ty : Ty Γ) : LayoutHasty ⟨p, none⟩ (.plain ty) (.plain (.hasty p ty))
  | shared (p : LayoutPath Γ) (κ : LftTerm Γ) (ty : Ty Γ) :
      LayoutHasty p (.shared κ (.plain ty)) (.hasty p (.shared κ ty))
  | unique (p : LayoutPath Γ) (κ : LftTerm Γ) (ty : Ty Γ) :
      LayoutHasty p (.unique κ (.plain ty)) (.hasty p (.unique κ ty))
  | owned (p : LayoutPath Γ) (allocation : LayoutWidth Γ) (ty : Ty Γ) :
      LayoutHasty p (.owned allocation (.plain ty)) (.owned p allocation (.typed ty))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
