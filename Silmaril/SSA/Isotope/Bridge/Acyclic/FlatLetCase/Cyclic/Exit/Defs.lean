module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified.Defs

/-! # A zero-block flat graph that exits at once

`exitT`: no blocks, one exit; the entry jumps to exit `0` with `()`. Its
original region is a `cfgZero` region. `exitWitness` types it over `Ty α`
with the same captured context and exit type as `loopWitness`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The flat graph with no blocks whose entry exits `0` with `()`. -/
def exitT (Φ : Type) : FiniteCFG Φ 0 1 0 :=
  ⟨.br 0 .unit, Fin.elim0⟩

/-- No block parameters. -/
abbrev noRows (α : Type) : Fin 0 → Ty α := Fin.elim0

/-- The typed flat graph of `exitT`. -/
def exitWitness : Witness (exitT Φ) (.nil : BoundCtx (Ty α) 0) (noRows α) (exitTypes α) where
  entry := Body.br (L := SSA.FiniteSum.append (noRows α) (exitTypes α)) (0 : Fin 1)
    ⟨.unit, (.unit : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) .nil .unit
      Silmaril.unit)⟩
  block i := i.elim0

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
