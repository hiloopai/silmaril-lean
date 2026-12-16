module

public import Silmaril.SSA.PoolTraces.Uniformity.Ledger.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms

/-!
# Exclusive clocks and a checked prefix of the history

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

/-- Zero is absent. Any positive reading owns the clock exclusively. -/
structure Clock where
  n : ℕ

instance : Nominal ℤ Clock := Nominal.discrete _ _

instance : NomSepAlg ℤ Clock where
  toNominal := inferInstance
  Join x y z := (x.n = 0 ∨ y.n = 0) ∧ x.n + y.n = z.n
  emp := ⟨0⟩
  join_emp _ := ⟨.inr rfl, rfl⟩
  join_comm := by intros; omega
  join_assoc := by
    intro a b c ab abc h g
    exact ⟨⟨b.n + c.n⟩, by dsimp; omega⟩
  join_func := by rintro _ _ ⟨i⟩ ⟨j⟩ h g; congr 1; dsimp at *; omega
  join_cancel := by rintro ⟨i⟩ ⟨j⟩ _ _ h g; congr 1; dsimp at *; omega
  join_smul _ _ _ _ h := h

/-- The writer owns clock n+1 before issuing ticket n. A reader
with clock m requires all consecutive pairs strictly below m to fit. -/
abbrev State := Ledger × Clock × Clock
scoped instance stateAlg : SepAlg State := (inferInstance : NomSepAlg ℤ State).toSepAlg

/-- The child owns one ticket. Its return postcondition is empty. -/
abbrev Formula := Unit ⊕ ℤ
abbrev done : Formula := .inl ()

scoped instance tokenAlg : SepAlg (Tok ℤ Formula) := (inferInstance : NomSepAlg ℤ (Tok ℤ Formula)).toSepAlg

def Checked (w : State) : Prop :=
  (w.2.1.n = 0 ∨ w.2.2.n < w.2.1.n) ∧
    ∀ a b i x y, i + 1 < w.2.2.n →
      w.1.val a = some ⟨(i, x)⟩ → w.1.val b = some ⟨(i + 1, y)⟩ → permits a x y

end SSA.Refinement.Uniform
