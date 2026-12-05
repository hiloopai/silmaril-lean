module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs

/-! # The bounded reachable cycle as a typed flat graph

`loopWitness` types `loopT Φ` (one block with parameter `unit + unit`, one
exit `unit`, entry `br 0 (inl ())`) over `Ty α`. `residualTm` is its finite
residual: the outward exit `0` with `()`, as the packed LetCase value
`inl ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LambdaSSA.Region (packedExitType)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The block parameter type `unit + unit`. -/
abbrev rowTypes (α : Type) : Fin 1 → Ty α := fun _ => Silmaril.coprod Silmaril.unit Silmaril.unit

/-- The single outward exit, of type `unit`. -/
abbrev exitTypes (α : Type) : Fin 1 → Ty α := fun _ => Silmaril.unit

/-- The typed flat graph of `loopT`. -/
def loopWitness : Witness (loopT Φ) (.nil : BoundCtx (Ty α) 0) (rowTypes α) (exitTypes α) where
  entry := Body.br (L := SSA.FiniteSum.append (rowTypes α) (exitTypes α)) (0 : Fin 2)
    ⟨.inl .unit, (.inl .unit : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) .nil
      (.inl .unit) (Silmaril.coprod Silmaril.unit Silmaril.unit))⟩
  block _ := Body.case (A := Silmaril.unit) (B := Silmaril.unit)
    ⟨.bv 0, (.bv : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
      (BoundCtx.nil.snoc (Silmaril.coprod Silmaril.unit Silmaril.unit)) (.bv 0)
      (Silmaril.coprod Silmaril.unit Silmaril.unit))⟩
    (Body.br (0 : Fin 2) ⟨.inr .unit, (.inr .unit : LetCase.LocallyNameless.Derivation Φ
      (Ctx.nil : Ctx Empty (Ty α)) _ (.inr .unit) (Silmaril.coprod Silmaril.unit Silmaril.unit))⟩)
    (Body.br (1 : Fin 2) ⟨.unit, (.unit : LetCase.LocallyNameless.Derivation Φ
      (Ctx.nil : Ctx Empty (Ty α)) _ .unit Silmaril.unit)⟩)

/-- The finite residual: exit `0` with `()`, packed. -/
def residualTm : LetCase.LocallyNameless.Tm Empty Φ 0 := .inl .unit

def residualD : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) .nil residualTm
    (packedExitType (List.ofFn (exitTypes α))) :=
  .inl .unit

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
