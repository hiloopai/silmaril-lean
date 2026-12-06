module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Lifted.Defs
public import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel

/-! # Proofs: the lifted outcome order is an ordered model -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Semantics.NondeterministicTrace
open TraceModel (KT)

variable {W T : Type} [Monoid W] (O : TraceOrder W T)

theorem hle_pure {A : Type} (a : A) : HLe O (pure a : Tagged W T A) (pure a) :=
  fun o ho => ⟨o, ho, OutLe.refl O o⟩

/-- **Sequencing is monotone** in the lifted order. -/
theorem bind_hmono {A B : Type} {p p' : Tagged W T A} {k k' : A → Tagged W T B}
    (hp : HLe O p p') (hk : ∀ a, HLe O (k a) (k' a)) : HLe O (p >>= k) (p' >>= k') := by
  rintro ⟨r, w⟩ h
  rw [Tagged.mem_bind] at h
  rcases h with ⟨t, rfl, ht⟩ | ⟨a, u, v, ha, hka, rfl⟩
  · obtain ⟨⟨r', w'⟩, h', hr, hw⟩ := hp _ ht
    cases r' with
    | ok _ => exact hr.elim
    | error t' => exact ⟨(.error t', w'), Tagged.mem_bind.mpr (Or.inl ⟨t', rfl, h'⟩), hr, hw⟩
  · obtain ⟨⟨r', u'⟩, h', hr, hu⟩ := hp _ ha
    cases r' with
    | error _ => exact hr.elim
    | ok a' =>
      have e : a = a' := hr
      subst e
      obtain ⟨⟨r'', v'⟩, h'', hr', hv⟩ := hk a _ hka
      exact ⟨(r'', u' * v'), Tagged.mem_bind.mpr (Or.inr ⟨a, u', v', h', h'', rfl⟩), hr', O.wle_mul hu hv⟩

theorem map_hmono {A B : Type} {p p' : Tagged W T A} (f : A → B) (hp : HLe O p p') :
    HLe O (f <$> p) (f <$> p') := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind_hmono O hp (fun a => hle_pure O (f a))

theorem mem_body {A B : Type} (f : A → Tagged W T (B ⊕ A)) (a : A) (s : Except T B ⊕ A) (u : W) :
    (s, u) ∈ Finite.outcomes (Silmaril.Elgot.ExceptT.body f a) ↔
      ∃ e, (e, u) ∈ (f a).outcomes ∧ Silmaril.Elgot.ExceptT.distribute e = s := by
  unfold Silmaril.Elgot.ExceptT.body
  rw [Finite.outcomes_bind_pure]
  constructor
  · rintro ⟨⟨e, u'⟩, he, hs⟩
    simp only [Prod.map, Prod.mk.injEq, id] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨(e, u), he, rfl⟩

/-- **Iteration is monotone** in the lifted order, by induction on finite
runs. -/
theorem iter_hmono {A B : Type} {F G : A → Tagged W T (B ⊕ A)} (h : ∀ a, HLe O (F a) (G a)) (a : A) :
    HLe O (Silmaril.Elgot.iter F a) (Silmaril.Elgot.iter G a) := by
  rintro ⟨r, w⟩ hr
  rw [Tagged.mem_iter] at hr
  induction hr with
  | @done a r w hd =>
    obtain ⟨e, he, hes⟩ := (mem_body F a _ w).mp hd
    obtain ⟨⟨e', w'⟩, he', hl, hw⟩ := h a _ he
    rcases e with t | (b | next) <;> rcases e' with t' | (b' | next') <;>
      simp [Silmaril.Elgot.ExceptT.distribute, ResLe] at hes hl
    · subst hes
      exact ⟨(.error t', w'), (Tagged.mem_iter G a _ _).mpr (.done ((mem_body G a _ _).mpr ⟨_, he', rfl⟩)), hl, hw⟩
    · subst hes hl
      exact ⟨(.ok b, w'), (Tagged.mem_iter G a _ _).mpr (.done ((mem_body G a _ _).mpr ⟨_, he', rfl⟩)),
        rfl, hw⟩
  | @more a next r u v hm _ ih =>
    obtain ⟨e, he, hes⟩ := (mem_body F a _ u).mp hm
    obtain ⟨⟨e', u'⟩, he', hl, hu⟩ := h a _ he
    rcases e with t | (b | next₀) <;> rcases e' with t' | (b' | next') <;>
      simp [Silmaril.Elgot.ExceptT.distribute, ResLe] at hes hl
    subst hes hl
    obtain ⟨⟨r', v'⟩, hv', hr, hv⟩ := ih
    rw [Tagged.mem_iter] at hv'
    exact ⟨(r', u' * v'), (Tagged.mem_iter G a _ _).mpr (.more ((mem_body G a _ _).mpr ⟨_, he', rfl⟩) hv'), hr,
      O.wle_mul hu hv⟩

theorem comp_mono {X Y Z : KT W T} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : (liftedOrder O X Y).le f f')
    (hg : (liftedOrder O Y Z).le g g') : (liftedOrder O X Z).le (f ≫ g) (f' ≫ g') := by
  intro x
  rw [Kleisli.Type.comp_of_eq_kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight]
  exact bind_hmono O (hf x) (fun y => hg y)

theorem whiskerLeft_mono (X : KT W T) {Y Z : KT W T} {f g : Y ⟶ Z} (h : (liftedOrder O Y Z).le f g) :
    (liftedOrder O _ _).le (X ◁ f) (X ◁ g) := by
  intro p
  exact map_hmono O (p := f.of p.2) (p' := g.of p.2) (fun z => (p.1, z)) (h p.2)

theorem desc_mono {X Y Z : KT W T} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : (liftedOrder O X Z).le f f')
    (hg : (liftedOrder O Y Z).le g g') : (liftedOrder O _ _).le (coprod.desc f g) (coprod.desc f' g') := by
  rw [← Kleisli.Type.coprodIsoSum_hom_sumElim, ← Kleisli.Type.coprodIsoSum_hom_sumElim]
  intro x
  rw [Kleisli.Type.comp_of_eq_kleisliRight, Kleisli.Type.comp_of_eq_kleisliRight]
  refine bind_hmono O (fun o ho => ⟨o, ho, OutLe.refl O o⟩) (fun s => ?_)
  cases s with
  | inl a => exact hf a
  | inr b => exact hg b

theorem iterate_mono {X Y : KT W T} {f g : X ⟶ Y ⨿ X} (h : (liftedOrder O _ _).le f g) :
    (liftedOrder O _ _).le (CategoryTheory.iterate f) (CategoryTheory.iterate g) := by
  intro x
  rw [Kleisli.Type.iterate_of, Kleisli.Type.iterate_of]
  have hfg := comp_mono O h (fun _ o ho => ⟨o, ho, OutLe.refl O o⟩ :
    (liftedOrder O _ _).le (Kleisli.Type.coprodIsoSum (Tagged W T) Y X).hom
      (Kleisli.Type.coprodIsoSum (Tagged W T) Y X).hom)
  exact iter_hmono O (A := X.of) (B := Y.of) hfg x

theorem liftedLaws_proof : letI := liftedOrder O; Laws (KT W T) := by
  let _ := liftedOrder O
  exact
    { comp_mono := comp_mono O
      whiskerLeft_mono := whiskerLeft_mono O
      desc_mono := desc_mono O
      iterate_mono := iterate_mono O }

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted
