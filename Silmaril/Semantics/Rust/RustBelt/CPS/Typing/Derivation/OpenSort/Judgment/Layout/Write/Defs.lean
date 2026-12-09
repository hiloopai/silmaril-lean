module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}

/-- Basic write accesses. Owning storage can change its contents at equal
width. A live unique reference keeps its invariant pointee type. -/
inductive LayoutWrite (E : Edges Γ) (L : LocalLifetimes Γ) (ty : Ty Γ) where
  | owned (allocation : LayoutWidth Γ) (before : LayoutContents Γ)
  | unique (κ : LftTerm Γ) (alive : LifetimeAlive E L κ)

def LayoutWrite.input (access : LayoutWrite E L ty) (dst : LayoutPath Γ) : LayoutResource Γ :=
  match access with
  | .owned n before => .owned dst n before
  | .unique κ _ => .hasty dst (.unique κ ty)

def LayoutWrite.output (access : LayoutWrite E L ty) (dst : LayoutPath Γ) : LayoutResource Γ :=
  match access with
  | .owned n _ => .owned dst n (.typed ty)
  | .unique κ _ => .hasty dst (.unique κ ty)

/-- Twrite-own's equality of the old and replacement widths at the same
valuation. Twrite-bor fixes both types to the reference's pointee. -/
def LayoutWrite.WidthMatches {GF : BundledGFunctors} [TypeG GF]
    (access : LayoutWrite E L ty) (env : Env GF Γ) : Prop :=
  match access with
  | .owned _ before => (ty.interp env).ty.size = (before.interp env).1
  | .unique .. => True

/-- Assignment consumes the RHS entry. Only the updated destination is
returned, weakened under the unused instruction-result slot. -/
def LayoutWrite.instruction (access : LayoutWrite E L ty) (dst rhs : LayoutPath Γ) :
    LayoutInstructionJudgment Γ :=
  ⟨E, L, [access.input dst, .hasty rhs ty], .assignOne dst rhs,
    [(access.output dst).subst Substitution.weakenVal]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
