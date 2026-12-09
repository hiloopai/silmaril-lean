module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- Ordered layout inclusion. Each primitive describes an auditable
change to the source resources, including the resulting blocked entries. -/
inductive LayoutIncl (E : Edges Γ) (L : LocalLifetimes Γ) :
    LayoutResources Γ → LayoutResources Γ → Prop where
  | perm {T U} : T.Perm U → LayoutIncl E L T U
  | weaken (removed tail : LayoutResources Γ) : LayoutIncl E L (removed ++ tail) tail
  | trans {T U V} : LayoutIncl E L T U → LayoutIncl E L U V → LayoutIncl E L T V
  | frameLeft (frame : LayoutResources Γ) {T U} :
      LayoutIncl E L T U → LayoutIncl E L (frame ++ T) (frame ++ U)
  | frameRight (frame : LayoutResources Γ) {T U} :
      LayoutIncl E L T U → LayoutIncl E L (T ++ frame) (U ++ frame)
  | split (mode : LayoutProductMode Γ) (base : LayoutPath Γ) (fields : LayoutTypes Γ) :
      LayoutIncl E L [mode.whole base fields] (mode.fields base fields)
  | merge (mode : LayoutProductMode Γ) (base : LayoutPath Γ) (fields : LayoutTypes Γ) :
      fields.Nonempty → LayoutIncl E L (mode.fields base fields) [mode.whole base fields]
  | borrow (path : LayoutPath Γ) (allocation : LayoutWidth Γ) (ty : LayoutType Γ) (κ : LftTerm Γ) :
      LayoutIncl E L [.hastyLayout path (.owned allocation ty)] (layoutBorrowOutput path allocation ty κ)
  | reborrowUnique (path : LayoutPath Γ) (ty : LayoutType Γ) (long short : LftTerm Γ) :
      LifetimeIncl E L short long →
      LayoutIncl E L [.hastyLayout path (.unique long ty)] (layoutUniqueReborrowOutput path ty long short)
  | reborrowShared (path : LayoutPath Γ) (ty : LayoutType Γ) (long short : LftTerm Γ) :
      LifetimeIncl E L short long →
      LayoutIncl E L [.hastyLayout path (.shared long ty)] (layoutSharedReborrowOutput path ty long short)
  | share (path : LayoutPath Γ) (ty : LayoutType Γ) (κ : LftTerm Γ) :
      LifetimeAlive E L κ → LayoutIncl E L [.hastyLayout path (.unique κ ty)] [.hastyLayout path (.shared κ ty)]
  | subtype {p a b source target} : LayoutHasty p a source → LayoutHasty p b target →
      LayoutSubtype E L a b → LayoutIncl E L [source] [target]
  | owningSubtype {p mode a b source target} : LayoutOwnedAt p mode a source → LayoutOwnedAt p mode b target →
      LayoutPointeeSubtype E L a b → LayoutIncl E L [source] [target]
  | copy {p ty source} : LayoutHasty p ty source → LayoutCopy ty →
      LayoutIncl E L [source] [source, source]
  | ownedContents (path : LayoutPath Γ) (allocation : LayoutWidth Γ) (ty : Ty Γ) :
      LayoutIncl E L [.hastyLayout path (.owned allocation (.plain ty))] [.owned path allocation (.typed ty)]

/-- The frozen extraction shape. Operational inputs appear in their
requested order, followed by the residual entries. -/
def LayoutExtract (E : Edges Γ) (L : LocalLifetimes Γ) (input T rest : LayoutResources Γ) : Prop :=
  LayoutIncl E L T (input ++ rest)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
