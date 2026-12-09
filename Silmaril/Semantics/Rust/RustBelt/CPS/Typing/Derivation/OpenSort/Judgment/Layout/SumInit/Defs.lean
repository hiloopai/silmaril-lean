module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}
variable {E : Edges Γ} {L : LocalLifetimes Γ} {A : TraitContext Γ}
variable {types : List (Ty Γ)} {payload : Ty Γ}

/-- The literal tag selects the corresponding payload in the source sum. -/
structure SumVariant (types : List (Ty Γ)) (payload : Ty Γ) where
  tag : Nat
  lookup : types[tag]? = some payload

/-- Tag-only injection applies to the unit variant and opens the entire
destination, including any padding. -/
def SumVariant.unitInstruction (variant : SumVariant types (.product .nil))
    (write : LayoutWrite E L (.sumOf types)) (dst : LayoutPath Γ) : LayoutInstructionJudgment Γ :=
  ⟨E, L, [write.input dst], .sumUnit variant.tag dst,
    [(write.output dst).subst Substitution.weakenVal]⟩

/-- Assignment consumes the selected payload as one runtime value. -/
def SumVariant.assignInstruction (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (dst rhs : LayoutPath Γ) : LayoutInstructionJudgment Γ :=
  ⟨E, L, [write.input dst, .hasty rhs payload], .sumAssign variant.tag dst rhs,
    [(write.output dst).subst Substitution.weakenVal]⟩

/-- Tagged memcpy opens a read of the selected payload and a write of the
whole sum. Both accessors return their own post-state. -/
def SumVariant.memcpyInstruction (variant : SumVariant types payload)
    (write : LayoutWrite E L (.sumOf types)) (read : LayoutRead A E L payload)
    (dst : LayoutPath Γ) (width : LayoutWidth Γ) (src : LayoutPath Γ) :
    LayoutInstructionJudgment Γ :=
  ⟨E, L, [write.input dst, read.input src], .sumMemcpy variant.tag dst width src,
    [write.output dst, read.output src].map (LayoutResource.subst Substitution.weakenVal)⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
