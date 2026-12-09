module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}

/-- The sole output owns uninitialized contents at the address returned
by new. Both widths are interpreted in the caller's valuation. -/
def newInstruction (E : Edges Γ) (L : LocalLifetimes Γ) (width : LayoutWidth Γ) :
    LayoutInstructionJudgment Γ :=
  let scopedWidth := width.subst Substitution.weakenVal
  ⟨E, L, [], .new width, [.owned ⟨.root (.var .here), none⟩ scopedWidth (.uninit scopedWidth)]⟩

/-- The delete operand consumes the specified owner. Its size and
allocation denominator are checked separately against the operand width. -/
def deleteInstruction (E : Edges Γ) (L : LocalLifetimes Γ) (addr : LayoutPath Γ)
    (width allocation : LayoutWidth Γ) (contents : LayoutContents Γ) :
    LayoutInstructionJudgment Γ :=
  ⟨E, L, [.owned addr allocation contents], .delete width addr, []⟩

def DeleteWidths {GF : BundledGFunctors} [TypeG GF] (env : Env GF Γ)
    (width allocation : LayoutWidth Γ) (contents : LayoutContents Γ) : Prop :=
  allocation.interp env = width.interp env ∧ (contents.interp env).1 = width.interp env

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
