module

public import Silmaril.SSA.Refinement.Uniform.Clock.Defs
import Silmaril.Proofs.SSA.Refinement.Uniform.Closure

/-!
# World and atomic ledger update

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

theorem checked_down {h g w : State} (hj : Join h g w) (hw : Checked w) : Checked h :=
  Proofs.down hj hw

theorem checked_smul (π : FinPerm ℤ) {w : State} (hw : Checked w) : Checked (π • w) :=
  Proofs.rename π hw

def invariant : StInv ℤ State where
  carrier := {w | Checked w}
  emp_mem := ⟨.inl rfl, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  down := checked_down
  smul_mem := checked_smul

abbrev World := invariant.St
abbrev Share := Part ℤ World Formula
scoped instance worldAlg : SepAlg World := (inferInstance : NomSepAlg ℤ World).toSepAlg
scoped instance shareAlg : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

/-- A writer with an arbitrary local ledger. -/
def writer (i : ℕ) (l : Ledger := emp) : World :=
  ⟨(l, ⟨i + 1⟩, ⟨0⟩), .inr (Nat.zero_lt_succ i), fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

/-- Test a prefix of the global ledger at a quiet observer move. -/
def reader (m : ℕ) : World :=
  ⟨(emp, ⟨0⟩, ⟨m⟩), .inl rfl, fun _ _ _ _ _ _ h => by cases h⟩

def ticket (k : ℤ) (v : Credit) : World :=
  ⟨(FMap.single k ⟨v⟩, ⟨0⟩, ⟨0⟩), .inl rfl, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

def sem : Formula → Set Share
  | .inl _ => ∅
  | .inr a => {p | ∃ v, p = (ticket a v, emp)}

/-- Advance a present writer. Absent writers stay absent. -/
def advance (w : World) : World :=
  ⟨(w.val.1, ⟨if w.val.2.1.n = 0 then 0 else w.val.2.1.n + 1⟩, w.val.2.2),
    by have h := w.property.1; dsimp; split <;> omega, w.property.2⟩

/-- The writer advances and adds exactly one fresh entry. -/
def Writes (w : World) (k : ℤ) (i : ℕ) (v : Rank ⊕ ℤ) (z : World) : Prop :=
  w.val.2.1.n = i + 1 ∧ Join (ticket k (i, v)) (advance w) z

end SSA.Refinement.Uniform
