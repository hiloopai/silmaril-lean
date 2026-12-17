module

public import Silmaril.SSA.RoundSides.Keys.Defs
import Silmaril.Proofs.SSA.RoundSides.Keys

/-! Token domains under joins in Neel Krishnaswami's SC resource algebra. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- Includes overlapping fractional shares. -/
theorem keys_join {p q r : Part A W F} (j : Join p q r) : keys r = keys p ∪ keys q :=
  Proofs.keys_join j

omit [NomSepAlg A W] in
/-- Occurrence as a token key implies occurrence in the tokens' support. -/
theorem keys_tokens (p : Part A W F) : keys p ⊆ supp (𝔸 := A) p.2 :=
  Proofs.keys_tokens p

omit [NomSepAlg A W] in
/-- Krishnaswami's (F) bounds keys, even without equivariance. -/
theorem named_of_tokens {sem : F → Set (Part A W F)} (h : TokNamed sem) : NamedKeys sem :=
  fun φ p hp => (keys_tokens p).trans (h φ p hp)

/-- For equivariant interpretations (F⁺) also implies the key bound. -/
theorem named_of_fixed {sem : F → Set (Part A W F)} (fixed : FixedKeys sem)
    (equiv : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) : NamedKeys sem :=
  Proofs.named_of_fixed fixed equiv

/-- In particular, a key occurs in the support of the whole part. -/
theorem keys_part (p : Part A W F) : keys p ⊆ supp (𝔸 := A) p := by
  rw [show supp (𝔸 := A) p = supp p.1 ∪ supp p.2 from supp_prod p.1 p.2]
  exact (keys_tokens p).trans Finset.subset_union_right

@[simp] theorem keys_emp : keys (emp : Part A W F) = ∅ := by
  change (∅ : Finset A) ∪ ∅ ∪ ∅ = ∅
  simp

omit [Infinite A] [Nominal A F]

@[simp] theorem keys_hdl (a : A) (Q : F) : keys (hdl W a Q) = {a} := by simp [keys, hdl]

@[simp] theorem keys_cell (a : A) (cl : LCell F) : keys (cell W a cl) = {a} := by simp [keys, cell]

@[simp] theorem keys_runTok (a : A) (Q : F) : keys (runTok W a Q) = {a} := by simp [keys, runTok]

end SSA.Pool.RoundSides
