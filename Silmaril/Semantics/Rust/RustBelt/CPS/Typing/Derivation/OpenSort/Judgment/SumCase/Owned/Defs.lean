module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}

/-- The sum reserves one tag cell. The rest is its largest payload width. -/
def sumPaddingWidth (sum payload : Ty Γ) : LayoutWidth Γ :=
  .sub (.sub (.sizeOf sum) (.cells 1)) (.sizeOf payload)

def sumPaddingOffset (payload : Ty Γ) : LayoutWidth Γ :=
  .add (.cells 1) (.sizeOf payload)

/-- The three layouts at the original allocation denominator. The base
may be a caller path or a continuation argument. -/
def ownedSumLayout (p : Path Γ) (allocation : LayoutWidth Γ)
    (sum payload : Ty Γ) : LayoutResources Γ :=
  [.owned ⟨p, some (.cells 0)⟩ allocation (.uninit (.cells 1)),
   .owned ⟨p, some (.cells 1)⟩ allocation (.typed payload),
   .owned ⟨p, some (sumPaddingOffset payload)⟩ allocation (.uninit (sumPaddingWidth sum payload))]

def SumCaseSite.ownedWhole (site : SumCaseSite Γ) (allocation : LayoutWidth Γ) : LayoutResource Γ :=
  .owned ⟨site.path, none⟩ allocation (.typed site.sumType)

def SumCaseSite.OwnedArmsValid (site : SumCaseSite Γ) (allocation : LayoutWidth Γ)
    (E : Edges Γ) (L : LocalLifetimes Γ) (C : LayoutContinuations Γ)
    (frame : LayoutResources Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ arm (member : arm ∈ site.arms),
    (LayoutBodyJudgment.mk E L C (ownedSumLayout site.path allocation site.sumType arm.1 ++ frame)
      (.plain (site.armCode arm member))).Valid GF ∨
    (LayoutBodyJudgment.mk E L C (site.ownedWhole allocation :: frame) (.plain (site.armCode arm member))).Valid GF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
