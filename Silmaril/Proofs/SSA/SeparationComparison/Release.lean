module

public import Silmaril.SSA.SeparationComparison.Standard.Thms
public import Silmaril.SSA.MergeRuns.Valley.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongCov.Thms

/-! The three failures in Neel Krishnaswami's *ssa-v2*, parallel §7.6.
New Silmaril proof by finite cover. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine MergeRuns

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {n : Finset A} {c d : Tree S.R X} {h k : W}

theorem ref_return_room {x : X} (ref : M.RefNom n c (Tree.ret x) h)
    (st : M.Step c h ∅ d k) : room k ⊆ room h := by
  rintro g ⟨w, j⟩
  let E : Env A W := ⟨W, id, fun _ N _ y => N = ∅ ∧ y = g⟩
  let _ : MulAction (FinPerm A) E.Q := inferInstanceAs (MulAction (FinPerm A) W)
  let D := n ∪ supp (𝔸 := A) g ∪ supp (emp : W)
  have hg : Supports (↑D : Set A) g :=
    (supp_supports g).mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))
  have he : Supports (↑D : Set A) (emp : W) :=
    (supp_supports _).mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have named : E.Named D := by
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · rintro π fix q N b t ⟨e, y⟩
      subst N
      subst t
      exact ⟨Finset.map_empty _, hg π fix⟩
    · rintro L q N b t le _ ⟨_, y⟩
      subst t
      exact hg.mono (Finset.coe_subset.mpr (le.trans Finset.subset_union_left))
  have run : M.ARuns E D c h (emp : W) (∅ ∪ ∅) (∅ ∪ ∅) d k g :=
    .step (join_emp h) st (join_emp k) (Finset.disjoint_empty_left _)
      (.move (acc := true) ⟨rfl, rfl⟩ j (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (.refl _ _ _ _))
  have fit : E.Fits h (emp : W) := ⟨h, join_emp h⟩
  obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp
    (ref.covers E D (emp : W) (Finset.subset_union_left.trans Finset.subset_union_left)
      named he fit g run.covers)
  exact r.of_ret.2.1 ▸ r.fits fit

open SSA.Std

private theorem give {F : Fam A ((model A).ty .unit) (Heap A)} {z : (model A).T PUnit}
    {l : A} {v : Val A} {D : Finset A} (sz : Supports (↑D : Set A) z)
    (hd : F.Determinate) (hm : Heap.single l v ∈ F.sat PUnit.unit) :
    ¬ (model A).Mt.RefNom n (((model A).exhale .unit F).bind fun _ => z)
      (Tree.ret PUnit.unit) (Heap.single l v) := by
  intro ref
  have hs := step_exhale_of (M₀ := mach A) Heap.w1 hd (join_comm (join_emp (Heap.single l v))) hm
  have st := hs.op_bind (k := fun _ => z) (fun π f _ => sz π f) (Finset.disjoint_empty_left D)
  obtain ⟨w, j⟩ := ref_return_room ref st ⟨_, join_comm (join_emp (Heap.single l v))⟩
  exact Heap.not_mem_right j (l := l) (by simp) (by simp)

theorem release_failures (l : A) (v : Val A) (n : Finset A) :
    let M := (model A).Mt
    let h := Heap.single l v
    ¬ M.RefNom n (((model A).exhale .unit (ptF l v)).bind fun _ => inhalePtT l v)
        (Tree.ret PUnit.unit) h ∧
      ¬ M.RefNom n (refillCell l v) (writeT l v) h ∧
      ¬ M.RefNom n (((model A).havocT (ptAnyF l)).bind fun _ => writeT l v) (writeT l v) h := by
  intro M h
  have hd : (ptF l v).Determinate := by
    rintro w g h g' h' x y j j' rfl rfl
    exact ⟨rfl, join_cancel j j'⟩
  have si := supports_inhaleT (S₀ := asig A) (supp_ptF l v)
  have same := (agreeNom_iff.mp (agreeNom_write_same (l := l) (v := v) (h := h) (by simp [h, Heap.single_val]) n)).1
  refine ⟨give si hd rfl, fun ref => give si (ptAnyF_determinate l) ⟨v, rfl⟩ (ref.trans same), ?_⟩
  intro ref
  rw [havocT_eq, Tree.bind_assoc] at ref
  have sz : Supports (↑(insert l (supp (𝔸 := A) v)) : Set A) ((inhaleAnyT l).bind fun _ => writeT l v) := by
    intro π f
    rw [Tree.smul_bind, supports_inhaleAnyT (Finset.mem_insert_self ..) π f]
    congr 1
    funext _
    exact supports_writeT (Finset.mem_insert_self ..) (Finset.subset_insert ..) π f
  exact give sz (ptAnyF_determinate l) ⟨v, rfl⟩ (ref.trans same)

end SSA.SeparationComparison.Proofs
