module

public import Silmaril.SSA.PoolTraces.Uniformity.Ledger.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Prod.Thms

/-! A new resource model for **Neel Krishnaswami**'s concurrent SSA semantics.
An exclusive counter limits how much of the ledger a frame can validate. -/

@[expose] public section

namespace SSA.LocalPoolUniformity

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

/-- An exclusive register with no names. -/
abbrev Reg := Option (Excl ℕ)

scoped instance regAlg : NomSepAlg ℤ Reg where
  toNominal := Nominal.discrete _ _
  Join := OJoin
  emp := none
  join_comm := OJoin.comm
  join_assoc := OJoin.assoc
  join_func := OJoin.func
  join_cancel := OJoin.cancel
  join_emp := OJoin.none_right
  join_smul _ _ _ _ h := h

/-- Cells, the next index to allocate, and the checkpoint, respectively. -/
abbrev Store := Ledger × Reg × Reg
scoped instance storeAlg : SepAlg Store := (inferInstance : NomSepAlg ℤ Store).toSepAlg

/-- Check consecutive cells in the prefix strictly below the checkpoint.
Missing cells impose no condition. This makes validity hereditary. -/
def Checked (m : Ledger) (n : ℕ) : Prop :=
  ∀ a b i x y, i + 1 < n → m.val a = some ⟨(i, x)⟩ →
    m.val b = some ⟨(i + 1, y)⟩ → permits a x y

/-- A frame cannot validate an index the owner is about to allocate. -/
def Admissible (w : Store) : Prop :=
  ∀ j, w.2.2 = some ⟨j⟩ → (∀ i, w.2.1 = some ⟨i⟩ → j ≤ i) ∧ Checked w.1 j

end SSA.LocalPoolUniformity
