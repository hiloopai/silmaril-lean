module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Safety

/-! # Open pool tests for Neel Krishnaswami’s parallel §6.3 -/

public section

namespace SSA.ContextsComparison.Parallel.Proofs

open Nom Heap GhostHeap InhalePar SepAlg Machine
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {l m : 𝔸} {D : Finset 𝔸}

private def switch (l m : 𝔸) : Env 𝔸 (Heap 𝔸) where
  Q := Bool
  frame b := single (if b then m else l) (.num 0)
  move b N _ b' := b = false ∧ N = ∅ ∧ b' = true

private instance : MulAction (FinPerm 𝔸) (switch l m).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) Bool)

omit [Infinite 𝔸] in
private theorem named (hl : l ∈ D) (hm : m ∈ D) : (switch l m).Named D where
  frame π fix q := by
    cases q
    · change single l (.num 0) = π • single l (.num 0)
      rw [smul_single, fix l hl]; rfl
    · change single m (.num 0) = π • single m (.num 0)
      rw [smul_single, fix m hm]; rfl
  move _ _ _ _ _ _ h := by
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, Finset.map_empty _, rfl⟩
  made _ _ _ _ _ _ _ _ := fun _ _ => rfl

private theorem test_exit (E : Env 𝔸 (Heap 𝔸)) {q q' : E.Q} {c : Tree (GS 𝔸).R Unit}
    (hc : Tree.FinSupp 𝔸 c) (hl : l ∉ (E.frame q).dom)
    (h : (HM 𝔸).AExits E D c emp q ∅ ∅ () emp q') :
    (HM 𝔸).AExits E D (testT (ptFam l 0) c) emp q ∅ ∅ () emp q' := by
  have mem : single l (.num 0) ∈ (ptFam l 0).sat () := rfl
  have hj := join_single hl (.num 0)
  have hc' := Tree.finSupp_node_const (GhostHeap.exhA (ptFam l 0)) hc
  have ex := AExits.step (D := D) (join_comm hj)
    (step_exhA_fix (ptFam_determinate l 0) mem hj hc) (join_comm (join_emp (E.frame q)))
    (Finset.disjoint_empty_left _) (by simpa using h)
  have i := AExits.step (D := D) (join_comm (join_emp (E.frame q)))
    (step_inhA_fix (ptFam_sub l 0) mem hj hc') (join_comm hj)
    (Finset.disjoint_empty_left _) (by simpa using ex)
  simpa only [testT, Finset.empty_union] using i

private theorem separate (hne : l ≠ m) :
    (HM 𝔸).AExits (switch l m) D (c1 l m) emp false ∅ ∅ () emp true := by
  have hl : l ∉ ((switch l m).frame true).dom := by simp [switch, hne]
  have hm : m ∉ ((switch l m).frame false).dom := by simp [switch, hne.symm]
  have hr : (HM 𝔸).AExits (switch l m) D (Tree.ret ()) emp true ∅ ∅ () emp true :=
    .ret _ _ _ _
  have e := test_exit (switch l m) (Tree.finSupp_ret ()) hl hr
  have mv : (switch l m).move false ∅ true true := ⟨rfl, rfl, rfl⟩
  have s := AExits.move (D := D) mv (join_comm (join_emp _)) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (by simpa using e)
  exact test_exit (switch l m) (by unfold testT; fin_supp) hm (by simpa using s)

private theorem together {c : Tree (GS 𝔸).R Unit} {h h' : Heap 𝔸}
    {q q' : (switch l m).Q} {B N : Finset 𝔸} {x : Unit}
    (ex : (HM 𝔸).AExits (switch l m) D c h q B N x h' q') : c ≠ c1' l m := by
  induction ex with
  | ret => exact Tree.ret_ne_node _ _ _
  | step hj hs _ _ _ _ =>
    intro he
    rw [he] at hs
    apply c1'_no_step _ hs
    rw [hj.2]
    simp [switch, Heap.union]
    tauto
  | move _ _ _ _ _ ih => exact ih

variable {F : Type} [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 (Heap 𝔸) F)}
  {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {c : Tree (GS 𝔸).R Unit}

omit [Infinite 𝔸] in
private theorem pt (hl : l ∈ D) : Supports (↑D : Set 𝔸) (ptFam l 0) := by
  intro π h
  apply Fam.ext
  funext x
  change π • ({single l (.num 0)} : Set (Heap 𝔸)) = _
  rw [Set.smul_set_singleton, smul_single, h l hl]
  rfl

private theorem both (hl : l ∈ D) (hm : m ∈ D) : Supports (↑D : Set 𝔸) (bothFam l m) := by
  intro π h
  apply Fam.ext
  funext x
  change π • ({hLM l m} : Set (Heap 𝔸)) = _
  rw [Set.smul_set_singleton, hLM, Heap.smul_set, smul_single, h l hl, h m hm]
  rfl

omit [Infinite 𝔸] in
private theorem test_support (hs : Supports (↑D : Set 𝔸) 𝓟) (hc : Supports (↑D : Set 𝔸) c) :
    Supports (↑D : Set 𝔸) (testT 𝓟 c) :=
  Tree.supports_node_const (supports_inhA hs) (Tree.supports_node_const (supports_exhA hs) hc)

/-- In the older two-thread heap model the two tests agree in every fixed
frame. Embedded into the pinned run-token pools they fail even forward
refinement with no initial tokens. -/
theorem tests (hl : l ∈ D) (hm : m ∈ D) (hne : l ≠ m)
    (eqv : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) :
    (HM 𝔸).Agree (c1 l m) (c1' l m) {emp} ∧
    ¬ Pool.Le (HM 𝔸) sem D (c1 l m).thrF (c1' l m).thrF (emp, emp) := by
  refine ⟨c1_agree l m, fun h => ?_⟩
  have hr : Supports (↑D : Set 𝔸) (Tree.ret () : Tree (GS 𝔸).R Unit) :=
    fun π _ => Tree.smul_ret π ()
  have he := Pool.Le.refNom Heap.w1 (withGhost_equivariant heap_equivariant)
    (withGhost_noInvent heap_noInvent Heap.w1) eqv (test_support (pt hm) (test_support (pt hl) hr))
    (test_support (both hl hm) hr) (by simp [NomSepAlg.supp_emp]) h
  obtain ⟨_, _, _, ex, _⟩ := he.exits (switch l m) D false (by rfl) (named hl hm)
    (fun _ _ => rfl) ⟨_, join_comm (join_emp _)⟩ ∅ true (Res.mk ∅ ((), emp))
    ⟨∅, (), emp, separate hne, rfl⟩
  exact together ex rfl

/-- Both subjects are partially safe from every owned heap with no tokens. -/
theorem tests_safe (hl : l ∈ D) (hm : m ∈ D) (h : Heap 𝔸) :
    Pool.SafeRet (HM 𝔸) sem D (c1 l m).thrF (h, emp) ∧
    Pool.SafeRet (HM 𝔸) sem D (c1' l m).thrF (h, emp) := by
  have hr : Supports (↑D : Set 𝔸) (Tree.ret () : Tree (GS 𝔸).R Unit) := fun π _ => Tree.smul_ret π ()
  exact ⟨safe_test (pt hm) (ptFam_determinate m 0) (test_support (pt hl) hr)
    (safe_test (pt hl) (ptFam_determinate l 0) hr safe_ret),
    safe_test (both hl hm) (bothFam_determinate l m) hr safe_ret⟩

end SSA.ContextsComparison.Parallel.Proofs
