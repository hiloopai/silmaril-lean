module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Prod.Defs

/-! A family tests for a subresource. Dropping cells from the *whole*
need not preserve this test, even if the family is functional. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]

/-- The state contains a witness for reply `y`. -/
def Reads (P : Fam 𝔸 Y H) (h : H) (y : Y) : Prop :=
  ∃ r p, Join r p h ∧ p ∈ P.sat y

/-- Item 9(a) of Neel Krishnaswami's `notes/concurrent/ra/cas.md` §8.2.
The condition is on accepted resources, not on the surrounding frame. -/
def HeapOnly (P : Fam 𝔸 Y (H × C)) : Prop :=
  ∀ y p, p ∈ P.sat y → p.2 = emp

/-- Krishnaswami's decision 68. Erasing cells preserves membership with
the same heap and reply. The resource itself can contain cells. -/
def NoCell (P : Fam 𝔸 Y (H × C)) : Prop :=
  ∀ b h c, (h, c) ∈ P.sat b → (h, emp) ∈ P.sat b

/-- A potentially weaker condition on witnesses, sufficient for the same
reply when the machine cannot see the proof's cells. -/
def Visible (P : Fam 𝔸 Y (H × C)) : Prop :=
  ∀ h c y, Reads P (h, c) y → Reads P (h, emp) y

end Silmaril.SSA.MixedSafety
