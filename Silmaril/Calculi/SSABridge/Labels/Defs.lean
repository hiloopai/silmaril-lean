module

public import Silmaril.Calculi.SSABridge.Regions.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Record.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms

/-! # Neel Krishnaswami's λ_lab in native LetIter and λSSA -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless (Tm)
open Isotope (Value)
open Isotope.Morphism.SSAIter (decode)

universe u

variable {S : SSA.Sig} {Γ K : SSA.Ctx S} {P : S.CTy} {L : S.LTy}

/-- A region uses the ambient context. A label term also takes the erased
label argument at position zero. The result encodes the jump to the stoup. -/
def labelCode (t : SSA.LTm S Γ L P) : Tm Empty (Op S) (P.ext Γ).length :=
  toIter t.D

/-- For an arbitrary tree of label types, use one exit carrying the whole tag. -/
def labelRegion (t : SSA.LTm S Γ L P) : Isotope.LambdaSSA.Region (Op S) :=
  toRegion t.D

/-- Convert a source record tag to a native ordered exit tag. At depth zero
the input and output have empty type. Under a left injection, descend into
the older labels. A right injection names the newest label. -/
def repack {Φ : Type} (k n : Nat) : Tm Empty Φ (n + 1) :=
  match k with
  | 0 => .bv 0
  | k + 1 => .case (.bv 0) (.inr (repack k (n + 1))) (.inl (.bv 0))

/-- Runtime representation of exit number `j` in `SSA.lty K`. -/
def recordTag {α : Type u} : Nat → Value α → Value α
  | 0, v => .inr v
  | j + 1, v => .inl (recordTag j v)

/-- Run the translated computation once and convert its tag. -/
def recordCode (t : SSA.LTm S Γ (SSA.lty K) P) : Tm Empty (Op S) (P.ext Γ).length :=
  .let₁ (labelCode t) (repack K.length (P.ext Γ).length)

/-- Expose each source label as its own native exit, keeping the original
numbering and passing the untagged payload. -/
def recordRegion (t : SSA.LTm S Γ (SSA.lty K) P) : Isotope.LambdaSSA.Region (Op S) :=
  decode K.length (recordCode t)

end Silmaril.Calculi.SSABridge
