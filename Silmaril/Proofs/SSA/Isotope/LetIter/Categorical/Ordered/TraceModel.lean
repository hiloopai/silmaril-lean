module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Defs
public import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.SetModel

/-! # Proofs: the tagged trace Kleisli category is ordered -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Semantics.NondeterministicTrace

variable {W T : Type} [Monoid W]

/-- Sequencing is monotone in both arguments. -/
theorem bind_mono_proof {A B : Type} {p p' : Tagged W T A} {k k' : A → Tagged W T B}
    (hp : p.outcomes ⊆ p'.outcomes) (hk : ∀ a, (k a).outcomes ⊆ (k' a).outcomes) :
    (p >>= k).outcomes ⊆ (p' >>= k').outcomes := by
  rintro ⟨r, w⟩ h
  rw [Tagged.mem_bind] at h ⊢
  rcases h with ⟨t, rfl, ht⟩ | ⟨a, u, v, ha, hka, rfl⟩
  · exact Or.inl ⟨t, rfl, hp ht⟩
  · exact Or.inr ⟨a, u, v, hp ha, hk a hka, rfl⟩

theorem map_mono {A B : Type} {p p' : Tagged W T A} (f : A → B) (hp : p.outcomes ⊆ p'.outcomes) :
    (f <$> p).outcomes ⊆ (f <$> p').outcomes := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind_mono_proof hp (fun _ => subset_rfl)

theorem comp_mono {X Y Z : KT W T} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    f ≫ g ≤ f' ≫ g' := by
  intro x
  rw [Kleisli.Type.comp_of_eq_kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight]
  exact bind_mono_proof (hf x) (fun y => hg y)

theorem whiskerLeft_mono (X : KT W T) {Y Z : KT W T} {f g : Y ⟶ Z} (h : f ≤ g) : X ◁ f ≤ X ◁ g := by
  intro p
  exact map_mono (W := W) (T := T) (p := f.of p.2) (p' := g.of p.2) (fun z => (p.1, z)) (h p.2)

theorem desc_mono {X Y Z : KT W T} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    coprod.desc f g ≤ coprod.desc f' g' := by
  rw [← Kleisli.Type.coprodIsoSum_hom_sumElim, ← Kleisli.Type.coprodIsoSum_hom_sumElim]
  intro x
  rw [Kleisli.Type.comp_of_eq_kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight]
  refine bind_mono_proof subset_rfl (fun s => ?_)
  cases s with
  | inl a => exact hf a
  | inr b => exact hg b

/-- Iteration is monotone in its body. -/
theorem iter_mono_proof {A B : Type} {F G : A → Tagged W T (B ⊕ A)}
    (h : ∀ a, (F a).outcomes ⊆ (G a).outcomes) (a : A) :
    (Silmaril.Elgot.iter F a).outcomes ⊆ (Silmaril.Elgot.iter G a).outcomes := by
  have hle : Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body F) ≤
      Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body G) := by
    intro k b
    rw [Tagged.unfold_eq_bind, Tagged.unfold_eq_bind]
    exact bind_mono_proof (h b) (fun _ => subset_rfl)
  have hl := OrderHom.lfp.mono hle
  rw [← Tagged.iter_eq_lfp, ← Tagged.iter_eq_lfp] at hl
  exact hl a

theorem iterate_mono {X Y : KT W T} {f g : X ⟶ Y ⨿ X} (h : f ≤ g) :
    CategoryTheory.iterate f ≤ CategoryTheory.iterate g := by
  intro x
  rw [Kleisli.Type.iterate_of, Kleisli.Type.iterate_of]
  have hfg := comp_mono h (le_refl (Kleisli.Type.coprodIsoSum (Tagged W T) Y X).hom)
  exact iter_mono_proof (W := W) (T := T) (A := X.of) (B := Y.of) hfg x

theorem traceLaws_proof : Laws (KT W T) where
  comp_mono := comp_mono
  whiskerLeft_mono := whiskerLeft_mono
  desc_mono := desc_mono
  iterate_mono := iterate_mono

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.TraceModel
