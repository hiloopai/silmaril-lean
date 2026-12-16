module

public import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.GhostHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/GhostHeap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.GhostHeap

open Nom SepAlg Heap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem step_faultA (w : Heap 𝔸) : (HM 𝔸).step faultA w = none :=
  proof_step_faultA w

/-- `exhale 𝓟`, for a precise `𝓟` of which the state has a heap. -/
theorem step_exhA_eq {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (hdet : 𝓟.Determinate) {p w₀ w : Heap 𝔸}
    (hp : p ∈ 𝓟.sat ()) (hj : Join w₀ p w) :
    (HM 𝔸).step (exhA 𝓟) w = some {Res.mk ∅ ((), w₀)} := by
  rw [step_exhA, exhaleSet_eq hdet (e := ()) hj hp Heap.w1, orFault_singleton]
  rfl

/-! ## Assertions whose heaps have only names of the assertion -/

/-- The names of the heaps of an assertion are names of the assertion, if they are among
finitely many. -/
theorem supp_subset_supp_fam {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {s : Finset 𝔸}
    (hs : ∀ q ∈ 𝓟.sat (), supp (𝔸 := 𝔸) q ⊆ s) {p : Heap 𝔸} (hp : p ∈ 𝓟.sat ()) :
    supp (𝔸 := 𝔸) p ⊆ supp 𝓟 :=
  proof_supp_subset_supp_fam hs hp

/-- The assertion with the heaps `P`, whose names are among `s`. -/
def fixFam (P : Set (Heap 𝔸)) (s : Finset 𝔸) (h : ∀ p ∈ P, supp (𝔸 := 𝔸) p ⊆ s) :
    Fam 𝔸 Unit (Heap 𝔸) where
  sat := fun _ => P
  fs := ⟨s, by exact proof_fixFam_supports P s h⟩

theorem fixFam_sub {P : Set (Heap 𝔸)} {s : Finset 𝔸} {h : ∀ p ∈ P, supp (𝔸 := 𝔸) p ⊆ s}
    {p : Heap 𝔸} (hp : p ∈ P) : supp (𝔸 := 𝔸) p ⊆ supp (fixFam P s h) :=
  supp_subset_supp_fam (𝓟 := fixFam P s h) h hp

/-- `inhale 𝓟` binds no name, if the names of the heaps of `𝓟` are names of `𝓟`. -/
theorem inhaleSet_fix {𝓟 : Fam 𝔸 Unit (Heap 𝔸)}
    (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟) (w : Heap 𝔸) :
    inhaleSet (A := Unit) 𝓟 w =
      {o | ∃ p wp, p ∈ 𝓟.sat () ∧ Join w p wp ∧ o = Res.mk ∅ ((), wp)} :=
  proof_inhaleSet_fix hsub w

section Steps

variable {X : Type} [Nominal 𝔸 X]

/-- A step of `inhale 𝓟`: it adds a heap of `𝓟`, and the names of the heap that are not names
of `𝓟` are private to the step. -/
theorem step_inhA_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {κ : (GS 𝔸).R (inhA 𝓟) → Tree (GS 𝔸).R X}
    {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (inhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w p w' ∧ c' = κ () ∧ supp (𝔸 := 𝔸) p \ supp 𝓟 ⊆ B ∧
      Avoids B (Tree.node (inhA 𝓟) κ) :=
  proof_step_inhA_inv h

/-- A step of `inhale 𝓟`, if the names of the heaps of `𝓟` are names of `𝓟`. -/
theorem step_inhA_fix_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)}
    (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟)
    {κ : (GS 𝔸).R (inhA 𝓟) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸} {B : Finset 𝔸}
    {c' : Tree (GS 𝔸).R X} (h : (HM 𝔸).Step (Tree.node (inhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w p w' ∧ c' = κ () ∧ B = ∅ :=
  proof_step_inhA_fix_inv hsub h

/-- `inhale 𝓟` adds a heap of `𝓟`, if the names of the heaps of `𝓟` are names of `𝓟`. -/
theorem step_inhA_fix {𝓟 : Fam 𝔸 Unit (Heap 𝔸)}
    (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟) {c : Tree (GS 𝔸).R X} {w p wp : Heap 𝔸}
    (hp : p ∈ 𝓟.sat ()) (hj : Join w p wp) (hc : Tree.FinSupp 𝔸 c := by fin_supp) :
    (HM 𝔸).Step (Tree.node (inhA 𝓟) fun _ => c) w ∅ c wp :=
  Machine.Step.node_fin (b := ()) (Tree.finSupp_node_const _ hc) (step_inhA 𝓟 w)
    (by rw [inhaleSet_fix hsub]; exact ⟨p, wp, hp, hj, rfl⟩)

/-- A step of `exhale 𝓟`: it takes a heap of `𝓟` from the state. -/
theorem step_exhA_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {κ : (GS 𝔸).R (exhA 𝓟) → Tree (GS 𝔸).R X}
    {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (exhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w' p w ∧ c' = κ () ∧ B = ∅ :=
  proof_step_exhA_inv h

/-- A step of `exhale 𝓟`, for a precise `𝓟` of which the state has a heap. -/
theorem step_exhA_det {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (hdet : 𝓟.Determinate)
    {κ : (GS 𝔸).R (exhA 𝓟) → Tree (GS 𝔸).R X} {p w₀ w w' : Heap 𝔸} {B : Finset 𝔸}
    {c' : Tree (GS 𝔸).R X} (hp : p ∈ 𝓟.sat ()) (hj : Join w₀ p w)
    (h : (HM 𝔸).Step (Tree.node (exhA 𝓟) κ) w B c' w') : c' = κ () ∧ w' = w₀ ∧ B = ∅ := by
  obtain ⟨p', hp', hj', rfl, rfl⟩ := step_exhA_inv h
  exact ⟨rfl, (hdet hj' hj hp' hp).2, rfl⟩

/-- `exhale 𝓟` takes a heap of `𝓟`, for a precise `𝓟`. -/
theorem step_exhA_fix {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (hdet : 𝓟.Determinate)
    {c : Tree (GS 𝔸).R X} {p w₀ w : Heap 𝔸} (hp : p ∈ 𝓟.sat ()) (hj : Join w₀ p w)
    (hc : Tree.FinSupp 𝔸 c := by fin_supp) :
    (HM 𝔸).Step (Tree.node (exhA 𝓟) fun _ => c) w ∅ c w₀ :=
  Machine.Step.node_fin (b := ()) (Tree.finSupp_node_const _ hc) (step_exhA_eq hdet hp hj)
    (Set.mem_singleton _)

/-- A step of `read l`. -/
theorem step_readA_inv {l : 𝔸} {κ : (GS 𝔸).R (readA l) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X} {v : Val 𝔸} (e : w.val l = some v)
    (h : (HM 𝔸).Step (Tree.node (readA l) κ) w B c' w') : c' = κ v ∧ w' = w := by
  obtain ⟨O, b, hstep, hmem, hsub, -, -, rfl⟩ := h.node_inv
  obtain ⟨-, rfl, rfl⟩ := read_mem (b := b) e hstep hmem hsub
  exact ⟨rfl, rfl⟩

/-- A step of `free l`. -/
theorem step_freeA_inv {l : 𝔸} {κ : (GS 𝔸).R (freeA l) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸}
    {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X} (hl : l ∈ w.dom)
    (h : (HM 𝔸).Step (Tree.node (freeA l) κ) w B c' w') :
    c' = κ Tick.tick ∧ w' = w.erase l ∧ B = ∅ := by
  obtain ⟨O, b, hstep, hmem, hsub, -, -, rfl⟩ := h.node_inv
  obtain ⟨rfl, rfl, rfl⟩ := free_mem (b := b) hl hstep hmem hsub
  exact ⟨rfl, rfl, rfl⟩

/-- `free l` frees a cell of the state. -/
theorem step_freeA_fix {l : 𝔸} {c : Tree (GS 𝔸).R X} {w : Heap 𝔸} (hl : l ∈ w.dom)
    (hc : Tree.FinSupp 𝔸 c := by fin_supp) :
    (HM 𝔸).Step (Tree.node (freeA l) fun _ => c) w ∅ c (w.erase l) :=
  proof_step_freeA_fix hl hc

end Steps

/-! ## `l ↦ n` -/

theorem ptFam_sub (l : 𝔸) (n : ℕ) :
    ∀ p ∈ (ptFam l n).sat (), supp (𝔸 := 𝔸) p ⊆ supp (ptFam l n) :=
  proof_ptFam_sub l n

omit [Infinite 𝔸] in
theorem ptFam_determinate (l : 𝔸) (n : ℕ) : (ptFam l n).Determinate :=
  proof_ptFam_determinate l n

end SSA.GhostHeap
