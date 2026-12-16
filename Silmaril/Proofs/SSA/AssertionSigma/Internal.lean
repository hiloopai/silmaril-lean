module

public import Silmaril.SSA.AssertionSigma.Internal.Defs

/-! Representation by testing with the diagonal and taking indexed unions. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E U V : PSh C}

theorem sat_ext {q r : U ⟶ D.power A}
    (h : ∀ (i : C) (u : U.obj (op i)) x, Sat q u x ↔ Sat r u x) : q = r := by
  apply (D.contextual A U).injective
  ext i ⟨x, u⟩ ⟨⟩
  exact h i u x

theorem sat_preimage (p : D.Map A B) (q : U ⟶ D.power B) {i : C} (u : U.obj (op i)) x :
    Sat (q ≫ p.preimage) u x ↔ ∃ y ∈ p.val i x, Sat q u y := by
  rw [sat_precomp, Sat, Map.preimage, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨⟨y, v⟩, ⟨m, e⟩, k⟩
    change v = q.app (op i) u at e
    subst v
    exact ⟨y, m, k⟩
  · rintro ⟨y, m, k⟩
    exact ⟨(y, q.app (op i) u), ⟨m, rfl⟩, k⟩

theorem preimage_id (D : Dominance C) (A : PSh C) :
    (D.ofHom (𝟙 A)).preimage = 𝟙 _ := by
  apply sat_ext
  intro i u x
  rw [← Category.id_comp (D.ofHom (𝟙 A)).preimage, sat_preimage]
  exact ⟨fun ⟨y, m, k⟩ => (show y = x from m) ▸ k, fun k => ⟨x, rfl, k⟩⟩

theorem preimage_comp (p : D.Map A B) (r : D.Map B E) :
    (p.comp r).preimage = r.preimage ≫ p.preimage := by
  apply sat_ext
  intro i u x
  rw [← Category.id_comp (p.comp r).preimage, ← Category.id_comp r.preimage]
  simp only [sat_preimage]
  exact ⟨fun ⟨z, ⟨y, a, b⟩, c⟩ => ⟨y, a, z, b, c⟩, fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩

private theorem action_unions {t : D.power B ⟶ D.power A}
    (r : (i : C) → A.obj (op i) → Set (B.obj (op i)))
    (ht : ∀ ⦃U : PSh C⦄ (q : U ⟶ D.power B) (i : C) (u : U.obj (op i)) x,
      Sat (q ≫ t) u x ↔ ∃ y ∈ r i x, Sat q u y) : PreservesIndexedUnions t := by
  intro U V j q s h i v x
  simp only [ht]
  constructor
  · rintro ⟨y, m, k⟩
    obtain ⟨w, e, l⟩ := (h i v y).mp k
    exact ⟨w, e, y, m, l⟩
  · rintro ⟨w, e, y, m, k⟩
    exact ⟨y, m, (h i v y).mpr ⟨w, e, k⟩⟩

theorem preimage_laws (p : D.Map A B) :
    PreservesIndexedUnions p.preimage ∧ PreservesBinaryMeets p.preimage := by
  constructor
  · exact action_unions p.val (fun _ q _ => sat_preimage p q)
  · intro U q r s h i v x
    simp only [sat_preimage]
    constructor
    · rintro ⟨y, m, k⟩
      obtain ⟨k, l⟩ := (h i v y).mp k
      exact ⟨⟨y, m, k⟩, y, m, l⟩
    · rintro ⟨⟨y, m, k⟩, z, n, l⟩
      exact ⟨y, m, (h i v y).mpr ⟨k, p.single n m ▸ l⟩⟩

private theorem contextual_mem (s : Set (Points (A ⊗ U))) (h : s ∈ D.tests (A ⊗ U)) :
    ∃ q : U ⟶ D.power A, ∀ i (u : U.obj (op i)) x, Sat q u x ↔ ⟨i, (x, u)⟩ ∈ s := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨q, rfl⟩ := (D.contextual A U).surjective k
  exact ⟨q, fun _ _ _ => Iff.rfl⟩

theorem exists_intersection (q r : U ⟶ D.power A) : ∃ s, Intersection q r s :=
  contextual_mem _ (inter_mem ⟨D.contextual A U q, rfl⟩ ⟨D.contextual A U r, rfl⟩)

private theorem exists_top (D : Dominance C) (A U : PSh C) :
    ∃ q : U ⟶ D.power A, ∀ i (u : U.obj (op i)) x, Sat q u x := by
  let f : A ⊗ U ⟶ one C := { app _ := ↾fun _ => PUnit.unit }
  obtain ⟨q, h⟩ := (D.contextual A U).surjective (D.ofHom f)
  exact ⟨q, fun i u x => by unfold Sat; rw [h]; rfl⟩

private def diagonal (B : PSh C) : PartialGraph (B ⊗ B) (one C) where
  val _ z := {_y | z.1 = z.2}
  single _ _ := PUnit.ext _ _
  restrict f _ _ h := congrArg (B.map f.op) h

theorem openDiagonal_all (B : PSh C) : (all C).OpenDiagonal B :=
  ⟨⟨diagonal B, fun _ => trivial⟩, rfl⟩

private def Incidence (q : U ⟶ D.power B) : PSh C where
  obj i := {z : (B ⊗ U).obj i // Sat (i := i.unop) q z.2 z.1}
  map f := ↾fun z => ⟨(B ⊗ U).map f z.val, sat_restrict q f.unop z.property⟩
  map_id _ := by ext z : 3; apply Subtype.ext; simp; rfl
  map_comp _ _ := by ext z : 3; apply Subtype.ext; simp; rfl

private def point (q : U ⟶ D.power B) : Incidence q ⟶ B where
  app _ := ↾fun z => z.val.1
  naturality _ _ _ := rfl

private def parameter (q : U ⟶ D.power B) : Incidence q ⟶ U where
  app _ := ↾fun z => z.val.2
  naturality _ _ _ := rfl

/-- In each parameter fibre, an observation is the union of the singleton
tests of the points satisfying it. The index itself is a presheaf. -/
private theorem expand {t : D.power B ⟶ D.power A} (hj : PreservesIndexedUnions t)
    {d : B ⟶ D.power B} (hd : ∀ i (y : B.obj (op i)) z, Sat d y z ↔ z = y)
    (q : U ⟶ D.power B) {i : C} (v : U.obj (op i)) x :
    Sat (q ≫ t) v x ↔ ∃ y, Sat (d ≫ t) y x ∧ Sat q v y := by
  have split : IndexedUnion (parameter q) (point q ≫ d) q := by
    intro j u y
    constructor
    · intro h
      exact ⟨⟨(y, u), h⟩, rfl, (hd j y y).mpr rfl⟩
    · rintro ⟨⟨⟨w, u'⟩, h⟩, rfl, k⟩
      exact (hd j w y).mp k ▸ h
  rw [hj _ _ _ split i v x, Category.assoc]
  exact ⟨fun ⟨⟨⟨y, _⟩, h⟩, rfl, k⟩ => ⟨y, k, h⟩, fun ⟨y, k, h⟩ => ⟨⟨(y, v), h⟩, rfl, k⟩⟩

theorem indexedUnions_iff_kernel (e : D.OpenDiagonal B) (t : D.power B ⟶ D.power A) :
    PreservesIndexedUnions t ↔ ∃! k, IsKernel t k := by
  constructor
  · intro hj
    obtain ⟨d, hd⟩ := contextual_mem _ e
    refine ⟨d ≫ t, fun _ q _ => expand hj hd q, ?_⟩
    intro k hk
    apply sat_ext
    intro i y x
    rw [hk d]
    exact ⟨fun h => ⟨y, h, (hd i y y).mpr rfl⟩,
      fun ⟨z, h, a⟩ => (show z = y from (hd i y z).mp a) ▸ h⟩
  · rintro ⟨k, h, _⟩
    exact action_unions (fun _ x => {y | Sat k y x}) h

private theorem graph_single {t : D.power B ⟶ D.power A} (hj : PreservesIndexedUnions t)
    (hm : PreservesBinaryMeets t) {d : B ⟶ D.power B}
    (hd : ∀ i (y : B.obj (op i)) z, Sat d y z ↔ z = y)
    {i : C} {x : A.obj (op i)} {y z : B.obj (op i)}
    (hy : Sat (d ≫ t) y x) (hz : Sat (d ≫ t) z x) : y = z := by
  let f := CartesianMonoidalCategory.fst B B ≫ d
  let g := CartesianMonoidalCategory.snd B B ≫ d
  obtain ⟨s, h⟩ := exists_intersection f g
  have k := (hm f g s h i (y, z) x).mpr ⟨hy, hz⟩
  obtain ⟨w, _, l⟩ := (expand hj hd s (y, z) x).mp k
  obtain ⟨a, b⟩ := (h i (y, z) w).mp l
  exact ((hd i y w).mp a).symm.trans ((hd i z w).mp b)

theorem exists_preimage (e : D.OpenDiagonal B) {t : D.power B ⟶ D.power A}
    (hj : PreservesIndexedUnions t) (hm : PreservesBinaryMeets t) :
    ∃ p : D.Map A B, p.preimage = t := by
  obtain ⟨d, hd⟩ := contextual_mem _ e
  let g : PartialGraph A B :=
    { val := fun _ x => {y | Sat (d ≫ t) y x}
      single := fun h k => graph_single hj hm hd h k
      restrict := fun f _ _ h => sat_restrict _ f h }
  obtain ⟨q, hq⟩ := exists_top D B (one C)
  let ans := D.contextual A (one C) (q ≫ t)
  have ho {i : C} (x : A.obj (op i)) : D.Open (g.domain x) := by
    have eq : g.domain x = ans.toPartialGraph.domain (x, PUnit.unit) := by
      ext j f
      have a := expand hj hd q (i := j) PUnit.unit (A.map f.op x)
      exact ⟨fun ⟨y, h⟩ => ⟨PUnit.unit, a.mpr ⟨y, h, hq _ _ _⟩⟩,
        fun ⟨⟨⟩, h⟩ => let ⟨y, k, _⟩ := a.mp h; ⟨y, k⟩⟩
    rw [eq]
    exact ans.domain_open _
  let p : D.Map A B := ⟨g, ho⟩
  refine ⟨p, sat_ext fun i v x => ?_⟩
  rw [← Category.id_comp p.preimage, sat_preimage, ← Category.id_comp t, expand hj hd]
  rfl

theorem preimage_order (e : D.OpenDiagonal B) (p r : D.Map A B) :
    (∀ (i : C) (v : (D.power B).obj (op i)) x, Sat p.preimage v x → Sat r.preimage v x) ↔
      (∀ i x, p.val i x ⊆ r.val i x) := by
  constructor
  · intro h i x y hy
    obtain ⟨d, hd⟩ := contextual_mem _ e
    have k := (sat_preimage p d y x).mpr ⟨y, hy, (hd i y y).mpr rfl⟩
    obtain ⟨z, m, l⟩ := (sat_preimage r d y x).mp (h i (d.app (op i) y) x k)
    exact (show z = y from (hd i y z).mp l) ▸ m
  · intro h i v x
    rw [← Category.id_comp p.preimage, ← Category.id_comp r.preimage]
    simp only [sat_preimage]
    exact fun ⟨y, m, k⟩ => ⟨y, h i x m, k⟩

theorem preimage_injective (e : D.OpenDiagonal B) :
    Function.Injective (Map.preimage (D := D) (A := A) (B := B)) := by
  intro p r h
  ext i x y
  exact ⟨fun a => (preimage_order e p r).mp (by rw [h]; exact fun _ _ _ => id) i x a,
    fun a => (preimage_order e r p).mp (by rw [h]; exact fun _ _ _ => id) i x a⟩

theorem internal_representation (e : D.OpenDiagonal B) (t : D.power B ⟶ D.power A) :
    PreservesIndexedUnions t ∧ PreservesBinaryMeets t ↔
      ∃! g : A ⟶ D.lifting.obj B, (D.decode g).preimage = t := by
  constructor
  · rintro ⟨hj, hm⟩
    obtain ⟨p, h⟩ := exists_preimage e hj hm
    refine ⟨D.classify p, (congrArg Map.preimage (D.decode_classify p)).trans h, ?_⟩
    intro g hg
    have k : D.decode g = p := preimage_injective e (hg.trans h.symm)
    exact (D.classify_decode g).symm.trans (congrArg D.classify k)
  · rintro ⟨g, rfl, _⟩
    exact preimage_laws _

theorem openDiagonal_of_injective (empty : ∀ i, D.Open (⊥ : Sieve i))
    (mono : ∀ {i j : C} (f : j ⟶ i), Function.Injective (B.map f.op)) : D.OpenDiagonal B := by
  let g := diagonal B
  refine ⟨⟨g, ?_⟩, rfl⟩
  rintro i ⟨x, y⟩
  by_cases e : x = y
  · subst y
    exact D.open_of_id ⟨PUnit.unit, rfl⟩
  · have eq : g.domain (x, y) = ⊥ := by
      ext j f
      exact ⟨fun ⟨_, h⟩ => e (mono f h), False.elim⟩
    rw [eq]
    exact empty _

theorem total_power_subsingleton (A U : PSh C) : Subsingleton (U ⟶ (total C).power A) := by
  constructor
  intro p q
  apply (FunctorToTypes.functorHomEquiv A U _).injective
  ext i x : 5
  apply Subtype.ext
  exact (show ∀ y z : ((total C).sigma.obj i), y.val = z.val from
    fun y z => y.property.trans z.property.symm) _ _

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
