module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}

/-- The accessors agree on the transferred type. Each place has its own
input and output entry. The two outputs ignore the poison result. -/
def memcpyInstruction (write : LayoutWrite E L ty) (read : LayoutRead A E L ty)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ) : LayoutInstructionJudgment Γ :=
  ⟨E, L, [write.input dst, read.input src], .memcpy dst width src,
    [write.output dst, read.output src].map (LayoutResource.subst Substitution.weakenVal)⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
