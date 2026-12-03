module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}
variable {E : Edges Γ} {L : LocalLifetimes Γ} {κ : LftTerm Γ}

def CaseBorrow.layoutType (kind : CaseBorrow) (κ : LftTerm Γ) (ty : LayoutType Γ) : LayoutType Γ :=
  match kind with
  | .unique => .unique κ ty
  | .shared => .shared κ ty

/-- Frozen S-deref-bor-own and S-deref-bor-bor. The inner pointer cell
contains an owner or a unique reference. The outer reference mode fixes
the result mode, and its lifetime fixes the result lifetime. -/
inductive LayoutNestedRead (E : Edges Γ) (L : LocalLifetimes Γ) (κ : LftTerm Γ) where
  | owned (allocation : LayoutWidth Γ) (alive : LifetimeAlive E L κ)
  | unique (inner : LftTerm Γ) (alive : LifetimeAlive E L κ) (incl : LifetimeIncl E L κ inner)

def LayoutNestedRead.referent (read : LayoutNestedRead E L κ) (ty : LayoutType Γ) : LayoutType Γ :=
  match read with
  | .owned allocation _ => .owned allocation ty
  | .unique inner _ _ => .unique inner ty

/-- The instruction consumes the outer entry. Its only output is a view
of the pointee at the actual loaded value. The borrow's reconstruction
obligation remains inside the lifetime interpretation. -/
def LayoutNestedRead.instruction (read : LayoutNestedRead E L κ) (kind : CaseBorrow)
    (ty : LayoutType Γ) (path : LayoutPath Γ) : LayoutInstructionJudgment Γ :=
  ⟨E, L, [.hastyLayout path (kind.layoutType κ (read.referent ty))], .readOne path,
    [.hastyLayout ⟨.root (.var .here), none⟩ ((kind.layoutType κ ty).subst Substitution.weakenVal)]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
