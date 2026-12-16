module

import Silmaril.SSA.HeapOwnership.Thms

/-! Public client for the three ownership tests in Neel Krishnaswami's *ssa-v2*, A5.
The two location names suffice for every support bound. -/

namespace SSA.HeapOwnership.Client

open Nom SepAlg SSA.Std Machine NonblockingPaths.Op

private noncomputable abbrev M := (model ℕ).Mt
local notation "D" => ({0, 1} : Finset ℕ)
local notation "z" => (Val.num 0 : Val ℕ)
local notation "o" => (Val.num 1 : Val ℕ)
local notation "H" => Heap.single 0 z

private theorem named_cell {l : ℕ} (hl : l ∈ D) (i : ℕ) :
    supp (ptF l (.num i)) ⊆ D :=
  (supp_ptF l (.num i)).trans (by simpa [Val.supp_num] using hl)

private theorem named_part : supp H ⊆ D :=
  (supp_single_subset 0 z).trans (named_cell (by simp) 0)

private theorem here : (H).val 0 = some z := by simp [Heap.single_val]
private theorem missing : (H).val 1 ≠ some z := by simp [Heap.single_val]

-- The only cell belongs to the observer.
example : (stationary ℕ (Heap.single 0 o)).Named D :=
  stationary_named ((supp_single_subset 0 o).trans (named_cell (by simp) 1))

example :
    let E := stationary ℕ (Heap.single 0 o)
    M.AExitsTo E D (writeT 0 o) emp .unit ∅ .unit (Res.mk ∅ (PUnit.unit, emp)) ∧
      ∀ N r, ¬ M.AExitsTo E D (writes 0 z o) emp .unit N .unit r :=
  write_exit (Finset.notMem_empty 0) (by decide) D

example : ¬ M.RefNom D (writeT 0 o) (writes 0 z o) emp :=
  write_not_refNom (Finset.notMem_empty 0) (by decide) D

example : M.Agree (writes 0 z o) (writeT 0 o) Set.univ ∧
    ¬ M.AgreeNom D (writes 0 z o) (writeT 0 o) emp := by
  refine ⟨write_agree _ _ _, ?_⟩
  rw [write_agreeNom_iff (by decide) (by simp [NomSepAlg.supp_emp]) (by simp [Val.supp_num])]
  exact Finset.notMem_empty 0

-- Both ghost tests start with the cell at 0. The move is initially impossible.
example : (takeFrame H).Named D ∧ (takeFrame H).Fits H false ∧ ¬ (takeFrame H).Fits H true :=
  ⟨takeFrame_named named_part, ⟨_, join_emp H⟩, fun ⟨_, j⟩ =>
    Heap.not_mem_right j (l := 0) (by simp) (by simp [takeFrame])⟩

example : M.ACovers (takeFrame H) D (exhalesRev 1 z 0 z) H false true ∧
    ¬ M.ACovers (takeFrame H) D (exhales 1 z 0 z) H false true :=
  exhales_cover here missing D

example : ¬ M.RefNom D (exhalesRev 1 z 0 z) (exhales 1 z 0 z) H :=
  exhales_not_refNom here missing D

example : M.Agree (exhales 1 z 0 z) (exhalesRev 1 z 0 z) Set.univ ∧
    ¬ M.AgreeNom D (exhales 1 z 0 z) (exhalesRev 1 z 0 z) H :=
  ⟨exhales_agree (by decide) _ _, fun ag => exhales_not_refNom here missing D (agreeNom_iff.mp ag).2⟩

example : (ptF 1 z).Determinate ∧ (ptF 0 z).Determinate ∧
    H ∉ star ((ptF 1 z).sat PUnit.unit) (star ((ptF 0 z).sat PUnit.unit) Set.univ) := by
  refine ⟨ptF_determinate .., ptF_determinate .., ?_⟩
  rw [← exhales_agreeNom_iff (by decide) here (named_cell (by simp) 0) (named_cell (by simp) 0) named_part]
  exact fun ag => exhales_not_refNom here missing D (agreeNom_iff.mp ag).2

-- The stronger family requires 1, though the owned cell contains 0.
example : (ptF 0 o).Determinate ∧ (ptAnyF (0 : ℕ)).Determinate ∧
    (∀ a p, p ∈ (ptF 0 o).sat a → ∃ b, p ∈ (ptAnyF 0).sat b) :=
  ⟨ptF_determinate .., ptAnyF_determinate _, ptF_entails_any _ _⟩

example : M.ACovers (takeFrame H) D (weakExhale 0 PUnit.unit) H false true ∧
    ¬ M.ACovers (takeFrame H) D (havocExhale 0 o PUnit.unit) H false true :=
  havoc_cover here (by decide) PUnit.unit D

example : ¬ M.RefNom D (weakExhale 0 PUnit.unit) (havocExhale 0 o PUnit.unit) H :=
  havoc_not_refNom here (by decide) PUnit.unit D

example : ¬ M.AgreeNom D (havocExhale 0 o PUnit.unit) (weakExhale 0 PUnit.unit) H := by
  rw [havoc_agreeNom_iff (by simp) (named_cell (by simp) 1) ((supp_ptAnyF _).trans (by simp))
    named_part (by simp [supp_punit]), exact_owned_iff, here]
  decide

example : M.out (havocExhale 0 o PUnit.unit) H = none ∧
    M.out (weakExhale 0 PUnit.unit) H = some {some (Res.mk ∅ (PUnit.unit, (H).erase 0))} :=
  havoc_out here (by decide) PUnit.unit

end SSA.HeapOwnership.Client
