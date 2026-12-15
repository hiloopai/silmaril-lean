module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.InhalePar.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/InhalePar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.InhalePar

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem havoc_supp (k l : 𝔸) :
    ∀ p ∈ ({single k (Val.num 0), hTwo k l} : Set (Heap 𝔸)),
      supp (𝔸 := 𝔸) p ⊆ ({k, l} : Finset 𝔸) :=
  proof_havoc_supp k l

/-- `Q = k ↦ 0 ∨ (l ↦ 0 ∗ k ↦ 1)` -/
def havocFam (k l : 𝔸) : Fam 𝔸 Unit (Heap 𝔸) :=
  fixFam {single k (Val.num 0), hTwo k l} {k, l} (havoc_supp k l)

theorem mem_havocFam {k l : 𝔸} {p : Heap 𝔸} :
    p ∈ (havocFam k l).sat () ↔ p = single k (Val.num 0) ∨ p = hTwo k l := Iff.rfl

theorem havocFam_sub (k l : 𝔸) :
    ∀ p ∈ (havocFam k l).sat (), supp (𝔸 := 𝔸) p ⊆ supp (havocFam k l) := fun _ hp =>
  fixFam_sub (P := {single k (Val.num 0), hTwo k l}) hp

omit [Infinite 𝔸] in
theorem hTwo_val {k l : 𝔸} (hkl : k ≠ l) : (hTwo k l).val k = some (Val.num 1) :=
  proof_hTwo_val hkl

omit [Infinite 𝔸] in
theorem hTwo_ne {k l : 𝔸} (hkl : k ≠ l) : hTwo k l ≠ single k (Val.num 0) :=
  proof_hTwo_ne hkl

/-- `havoc Q = exhale Q; inhale Q` -/
noncomputable def havocT (k l : 𝔸) : Tree (GS 𝔸).R Unit :=
  Tree.node (exhA (havocFam k l)) fun _ => Tree.node (inhA (havocFam k l)) fun _ => Tree.ret ()

/-! ## 6.1: what `inhale Q` can add -/

omit [Infinite 𝔸] in
theorem join_start {k l : 𝔸} (hkl : k ≠ l) :
    Join (single l (Val.num 5)) (single k (Val.num 0)) (hStart k l) :=
  join_comm (join_single (h := single k (Val.num 0))
    (by rw [single_dom, Finset.mem_singleton]; exact fun e => hkl e.symm) (Val.num 5))

/-- `free l` frees `l`. -/
theorem exits_freeT {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : Unit} (hl : l ∈ w.dom)
    (h : (HM 𝔸).Exits (freeT l) w B z w') : w' = w.erase l := by
  obtain ⟨B₁, B₂, c₁, w₁, hs, hex, -⟩ := Machine.exits_node h
  obtain ⟨rfl, rfl, -⟩ := step_freeA_inv hl hs
  exact ((HM 𝔸).exits_ret_iff.1 hex).2.2

section Test

variable {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟)
  (hdet : 𝓟.Determinate) {c : Tree (GS 𝔸).R Unit} {w : Heap 𝔸}

include hsub hdet

/-- `test(Q); c` exits as `c` does, from the states beside which `Q` has a heap. -/
theorem exits_testT (hc : Tree.FinSupp 𝔸 c) {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸} :
    (HM 𝔸).Exits (testT 𝓟 c) w B z w' ↔
      (∃ p wp, p ∈ 𝓟.sat () ∧ Join w p wp) ∧ (HM 𝔸).Exits c w B z w' :=
  proof_exits_testT hsub hdet hc

/-- `test(Q); c` faults only if `c` does. -/
theorem faults_testT (h : (HM 𝔸).Faults (testT 𝓟 c) w) : (HM 𝔸).Faults c w :=
  proof_faults_testT hsub hdet h

/-- `test(Q); c` diverges only if `c` does. -/
theorem diverges_testT (h : (HM 𝔸).Diverges (testT 𝓟 c) w) : (HM 𝔸).Diverges c w :=
  proof_diverges_testT hsub hdet h

end Test

omit [Infinite 𝔸] in
/-- `l ↦ n` has a heap beside `w` exactly when `l` is free in `w`. -/
theorem ptFam_join {l : 𝔸} {n : ℕ} {w : Heap 𝔸} :
    (∃ p wp, p ∈ (ptFam l n).sat () ∧ Join w p wp) ↔ l ∉ w.dom :=
  proof_ptFam_join

theorem hLM_supp (l m : 𝔸) :
    ∀ p ∈ ({hLM l m} : Set (Heap 𝔸)), supp (𝔸 := 𝔸) p ⊆ ({l, m} : Finset 𝔸) :=
  proof_hLM_supp l m

/-- `l ↦ 0 ∗ m ↦ 0` -/
def bothFam (l m : 𝔸) : Fam 𝔸 Unit (Heap 𝔸) := fixFam {hLM l m} {l, m} (hLM_supp l m)

theorem bothFam_sub (l m : 𝔸) :
    ∀ p ∈ (bothFam l m).sat (), supp (𝔸 := 𝔸) p ⊆ supp (bothFam l m) := fun _ hp =>
  fixFam_sub (P := {hLM l m}) hp

/-- `c₁' = test(l ↦ 0 ∗ m ↦ 0)` -/
noncomputable def c1' (l m : 𝔸) : Tree (GS 𝔸).R Unit := testT (bothFam l m) (Tree.ret ())

/-- `c₁` exits, with the state as it was, exactly from the states in which `l` and `m` are
free. -/
theorem exits_c1 {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : Unit} :
    (HM 𝔸).Exits (c1 l m) w B z w' ↔ (l ∉ w.dom ∧ m ∉ w.dom) ∧ B = ∅ ∧ w' = w :=
  proof_exits_c1

theorem not_faults_c1 (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Faults (c1 l m) w := fun h =>
  Machine.not_faults_ret _ (faults_testT (ptFam_sub l 0) (ptFam_determinate l 0)
    (faults_testT (ptFam_sub m 0) (ptFam_determinate m 0) h))

theorem not_diverges_c1 (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Diverges (c1 l m) w := fun h =>
  Machine.not_diverges_ret _ (diverges_testT (ptFam_sub l 0) (ptFam_determinate l 0)
    (diverges_testT (ptFam_sub m 0) (ptFam_determinate m 0) h))

/-! ## 6.3: beside `c₂` -/

/-- par 6.3: from `[l ↦ 0] · u` the pool of `c₁` and `c₂` exits in `[m ↦ 0] · u`.  `c₁` tests
`m`; `c₂` runs to its end; `c₁` tests `l`. -/
theorem pool_c1_c2 {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom) (hm : m ∉ u.dom)
    (D : Finset 𝔸) :
    (HM 𝔸).PExits D (c1 l m) (c2 l m) (u.set l (Val.num 0)) ∅ () () (u.set m (Val.num 0)) :=
  proof_pool_c1_c2 hlm hl hm D

/-- `c₂` takes `[l ↦ 0] · u` to `[m ↦ 0] · u`. -/
theorem exits_c2 {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom) (hm : m ∉ u.dom)
    {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸}
    (h : (HM 𝔸).Exits (c2 l m) (u.set l (Val.num 0)) B z w') : w' = u.set m (Val.num 0) :=
  proof_exits_c2 hlm hl hm h

end SSA.InhalePar
