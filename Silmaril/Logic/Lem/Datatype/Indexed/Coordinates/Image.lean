module

public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Thms

/-! # Uniform guarded matches in target algebras with extra values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates
open Core

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} (h : L.Realizes D) {R : Results heads} (b : L.Branches D R)

/-- A one-step readback need only recognize constructed nodes. Its success
alone does not certify that all descendants represent finite source values. -/
structure Decoder where
  read : ∀ i q, R i q → Option (Σ c, Args L D R i q c)
  node : ∀ i q c xs, read i q (b i q c xs) = some ⟨c, xs⟩

variable {b} (v : Decoder b) (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)

def Decoder.probe (y : R i q) : Option (Args L D R i q c) := do
  let t ← v.read i q y
  if eq : t.1 = c then some (eq ▸ t.2) else none

include v in
theorem Decoder.injective : Function.Injective (fun t : Σ c, Args L D R i q c => b i q t.1 t.2) := by
  intro s t eq
  exact Option.some.inj ((v.node i q s.1 s.2).symm.trans ((congrArg (v.read i q) eq).trans (v.node i q t.1 t.2)))

/-- Exactly the image at this assignment. The predicate is mathematical
and need not be decidable for an arbitrary target algebra. -/
noncomputable def imageEquiv : Carrier D (heads i) q ≃ Set.range (h.fold b i q) :=
  Equiv.ofInjective _ (fold_injective_of h b (Decoder.injective v) i q)

def foldArgs (h : L.Realizes D) (b : L.Branches D R) (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) : Args L D R i q c :=
  fun j => Label.mapChildren q (h.fold b) (L.slot i c j) (h.ready i c j) (xs j)

/-- Substitute the fold at each child assignment, under pairs, lists
and earlier wrappers. No equality of off-tag selectors is needed. -/
theorem probe_fold (x : Carrier D (heads i) q) :
    v.probe i q c (h.fold b i q x) =
      if h.test i q c x then some (foldArgs h b i q c (h.select i q c x)) else none := by
  obtain ⟨t, xs, rfl⟩ := h.exhaustive i q x
  rw [h.fold_eq, Decoder.probe, v.node, h.test_make]
  rcases eq_or_ne t c with rfl | ne <;> simp [*]; rfl

theorem forall_image (p : R i q → Prop) :
    (∀ y ∈ Set.range (h.fold b i q), p y) ↔ ∀ x, p (h.fold b i q x) :=
  Set.forall_mem_range

theorem exists_image (p : R i q → Prop) :
    (∃ y ∈ Set.range (h.fold b i q), p y) ↔ ∃ x, p (h.fold b i q x) :=
  Set.exists_range_iff

/-- Finite represented values at each assignment. -/
abbrev Image (h : L.Realizes D) (b : L.Branches D R) : Results heads :=
  fun i q => Set.range (h.fold b i q)

noncomputable def imageMaps : Maps L D (Image h b) :=
  ⟨h.ready, imageEquiv h v⟩

/-- A target constructor applied to represented fields lands in the image. -/
def imageNode (h : L.Realizes D) (b : L.Branches D R) (i : H.Index) (q : Instance (heads i))
    (z : Σ t, Curried.Args q.2 (L.args i q.1 t)) : Image h b i q :=
  ⟨b i q z.1 (foldArgs h b i q z.1 z.2), h.make i q z.1 z.2, h.fold_eq b i q z.1 z.2⟩

theorem imageNode_eq :
    imageNode h b i q = (h.out i q).symm.trans (imageMaps h v i q) := by
  funext z; exact Subtype.ext (h.fold_eq b i q z.1 z.2).symm

/-- Invert the target injections only on finite represented values. -/
noncomputable def imageView : View L D (Image h b) :=
  fun k t => (Equiv.ofBijective (imageNode h b k t) (by
    rw [imageNode_eq h v]; exact Equiv.bijective _)).symm.trans
      (Equiv.sigmaCongrRight (args L (imageMaps h v) k t))

theorem image_preserves : Preserves h (ctor (imageView h v)) (imageMaps h v) := by
  intro k t a xs
  change _ = imageNode h b k t ⟨a, (args L (imageMaps h v) k t a).symm (args L (imageMaps h v) k t a xs)⟩
  rw [Equiv.symm_apply_apply]; exact Subtype.ext (h.fold_eq b k t a xs)

/-- The view restricted to the image agrees with the supplied target readback. -/
theorem image_read (y : Image h b i q) :
    v.read i q y.val =
      let z := imageView h v i q y
      some ⟨z.1, foldArgs h b i q z.1 ((args L (imageMaps h v) i q z.1).symm z.2)⟩ := by
  obtain ⟨⟨a, xs⟩, rfl⟩ := (imageView h v i q).symm.surjective y
  rw [Equiv.apply_symm_apply]; exact v.node i q a _

/-- Relativization can be dropped for every predicate precisely at onto instances. -/
theorem unrestricted_iff :
    (∀ p : R i q → Prop, (∀ x, p (h.fold b i q x)) ↔ ∀ y, p y) ↔ Function.Surjective (h.fold b i q) :=
  ⟨fun all => (all (· ∈ Set.range (h.fold b i q))).mp (fun x => ⟨x, rfl⟩),
    fun onto _ => ⟨fun ok y => (onto y).elim fun x e => e ▸ ok x, fun ok _ => ok _⟩⟩

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates
