module

public import Silmaril.SSA.HeapOwnership.Defs

/-! Two tests of Neel Krishnaswami's concurrent A5 by finite cover.
New proofs in the standard heap. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapOwnership.Proofs

open Nom SepAlg SSA.Std Machine

variable {A : Type} [DecidableEq A] [Infinite A] {l m : A} {v w : Val A} {h g : Heap A}
  {X : Type} [Nominal A X]

theorem ptF_determinate (l : A) (v : Val A) : (ptF l v).Determinate := by
  rintro t r p r' p' x y j j' rfl rfl
  exact ⟨rfl, join_cancel j j'⟩

theorem exact_owned_iff (h : Heap A) (l : A) (v : Val A) :
    h ∈ star ((ptF l v).sat PUnit.unit) Set.univ ↔ h.val l = some v := by
  constructor
  · rintro ⟨_, _, rfl, _, j⟩
    exact (of_join_single (join_comm j)).1
  · exact fun eq => ⟨_, _, rfl, Set.mem_univ _, join_comm (join_erase_single eq)⟩

theorem takeFrame_named {D : Finset A} (hg : supp g ⊆ D) : (takeFrame g).Named D := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · intro π fix q
    cases q
    · exact (Heap.smul_empty π).symm
    · exact (smul_eq_of_fixes_supp fun a ha => fix a (hg ha)).symm
  · rintro π _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, Finset.map_empty _, rfl, rfl⟩

/-- After a release, its former footprint fits as the new frame. -/
private theorem covers_release {F : Fam A ((model A).ty .unit) (Heap A)}
    {k : PUnit → (model A).T X} {S : Finset A} {r : Heap A} (hd : F.Determinate)
    (hp : g ∈ F.sat PUnit.unit) (hj : Join r g h) (hk : FunSupports (↑S : Set A) k)
    (D : Finset A) :
    (model A).Mt.ACovers (takeFrame g) D (((model A).exhale .unit F).bind k) h false true := by
  have st := (step_exhale_of (M₀ := mach A) Heap.w1 hd hj hp).op_bind hk (Finset.disjoint_empty_left _)
  have run : (model A).Mt.ARuns (takeFrame g) D (((model A).exhale .unit F).bind k)
      h false (∅ ∪ ∅) (∅ ∪ ∅) (k PUnit.unit) r true :=
    .step (join_emp h) st (join_emp r) (Finset.disjoint_empty_left _)
      (.move (acc := true) ⟨rfl, rfl, rfl, rfl⟩ hj (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) (.refl _ _ _ _))
  exact run.covers

/-- If the target frame clashes, reaching it requires the thread to release the exact cell. -/
private theorem cover_requires {k : PUnit → (model A).T X} {D : Finset A}
    (hm : h.val m = some w)
    (cov : (model A).Mt.ACovers (takeFrame (Heap.single m w)) D
      (((model A).exhale .unit (ptF l v)).bind k) h false true) :
    h.val l = some v := by
  have clash : ¬ (takeFrame (Heap.single m w)).Fits h true := by
    rintro ⟨_, j⟩
    exact Heap.not_mem_right j (l := m) (by simp [h.hdom, hm]) (by simp [takeFrame])
  obtain ⟨_, _, _, _, run⟩ := aCovers_iff.mp cov
  rcases run.of_op_bind (a := exhaleA .unit (ptF l v)) (k := k) rfl with
    ⟨_, _, _, moves⟩ | ⟨_, _, _, _, _, _, _, _, _, _, j, step, j', _⟩
  · exact (clash (moves.fits ⟨h, join_emp h⟩)).elim
  · obtain ⟨_, rfl, part, _⟩ := exhale_step_part Heap.w1 (ptF_determinate l v) j step j'
    exact (of_join_single part).1

private theorem not_ref_of_takeFrame {c d : (model A).T X}
    (sep : ∀ D, (model A).Mt.ACovers (takeFrame g) D c h false true ∧
      ¬ (model A).Mt.ACovers (takeFrame g) D d h false true) (n : Finset A) :
    ¬ (model A).Mt.RefNom n c d h := by
  intro ref
  let D := n ∪ supp g
  obtain ⟨yes, no⟩ := sep D
  exact no (ref.covers (takeFrame g) D false Finset.subset_union_left
    (takeFrame_named Finset.subset_union_right) (fun _ _ => rfl) ⟨h, join_emp h⟩ true yes)

theorem exhales_cover (hm : h.val m = some w) (hl : h.val l ≠ some v) (D : Finset A) :
    let E := takeFrame (Heap.single m w)
    (model A).Mt.ACovers E D (exhalesRev l v m w) h false true ∧
      ¬ (model A).Mt.ACovers E D (exhales l v m w) h false true := by
  intro E
  constructor
  · have hk := supports_exhale_ret (S₀ := asig A) (𝓠 := ptF l v)
      (u := (PUnit.unit, PUnit.unit)) (n := supp (ptF l v)) Finset.Subset.rfl
      (supp_subset fun _ _ => rfl)
    exact covers_release (ptF_determinate m w) rfl (join_erase_single hm)
      (fun π fix _ => hk π fix) D
  · exact fun cov => hl (cover_requires hm cov)

theorem exhales_not_refNom (hm : h.val m = some w) (hl : h.val l ≠ some v) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (exhalesRev l v m w) (exhales l v m w) h :=
  not_ref_of_takeFrame (exhales_cover hm hl) n

theorem havoc_cover (hw : h.val l = some w) (hne : w ≠ v) (u : X) (D : Finset A) :
    let E := takeFrame (Heap.single l w)
    (model A).Mt.ACovers E D (weakExhale l u) h false true ∧
      ¬ (model A).Mt.ACovers E D (havocExhale l v u) h false true := by
  intro E
  constructor
  · exact covers_release (ptAnyF_determinate l) ⟨w, rfl⟩ (join_erase_single hw)
      (fun π fix _ => supports_ret_of_supp (s := supp u) Finset.Subset.rfl π fix) D
  · intro cov
    rw [havocExhale, Ref.Model.havocT, Tree.bind_assoc] at cov
    exact hne (Option.some.inj (hw.symm.trans (cover_requires hw cov)))

theorem havoc_not_refNom (hw : h.val l = some w) (hne : w ≠ v) (u : X) (n : Finset A) :
    ¬ (model A).Mt.RefNom n (weakExhale l u) (havocExhale l v u) h :=
  not_ref_of_takeFrame (havoc_cover hw hne u) n

theorem exhales_agreeNom_iff (hlm : l ≠ m) (hm : h.val m = some w) {n : Finset A}
    (hp : supp (ptF l v) ⊆ n) (hq : supp (ptF m w) ⊆ n) (hh : supp h ⊆ n) :
    (model A).Mt.AgreeNom n (exhales l v m w) (exhalesRev l v m w) h ↔
      h ∈ star ((ptF l v).sat PUnit.unit) (star ((ptF m w).sat PUnit.unit) Set.univ) := by
  constructor
  · intro ag
    have hl : h.val l = some v := by
      by_contra ne
      exact exhales_not_refNom hm ne n (agreeNom_iff.mp ag).2
    have rem : (h.erase l).val m = some w := by simp [Heap.erase_val, hlm.symm, hm]
    exact ⟨_, _, rfl, (exact_owned_iff _ _ _).mpr rem, join_comm (join_erase_single hl)⟩
  · intro pre
    exact agreeNom_exhale_exhale (El := Ref.TyDen (base A)) equivariant noInvent Heap.w1
      (ptF_determinate l v) (ptF_determinate m w) hp hq hh pre

theorem ptF_entails_any (l : A) (v : Val A) :
    ∀ a p, p ∈ (ptF l v).sat a → ∃ b, p ∈ (ptAnyF l).sat b :=
  fun a _ eq => ⟨a, v, eq⟩

theorem havoc_agreeNom_iff (hl : l ∈ h.dom) {u : X} {n : Finset A}
    (hp : supp (ptF l v) ⊆ n) (hq : supp (ptAnyF l) ⊆ n) (hh : supp h ⊆ n) (hu : supp u ⊆ n) :
    (model A).Mt.AgreeNom n (havocExhale l v u) (weakExhale l u) h ↔
      h ∈ star ((ptF l v).sat PUnit.unit) Set.univ := by
  constructor
  · intro ag
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((h.hdom l).mp hl)
    by_cases eq : a = v
    · exact (exact_owned_iff h l v).mpr (eq ▸ ha)
    · exact (havoc_not_refNom ha eq u n (agreeNom_iff.mp ag).2).elim
  · intro pre
    rw [havocExhale, Ref.Model.havocT, Tree.bind_assoc]
    exact agreeNom_havoc_exhale (El := Ref.TyDen (base A)) noInvent Heap.w1 w2
      (ptF_entails_any l v) (ptF_determinate l v) (ptAnyF_determinate l) hp hq hh hu pre

end SSA.HeapOwnership.Proofs
