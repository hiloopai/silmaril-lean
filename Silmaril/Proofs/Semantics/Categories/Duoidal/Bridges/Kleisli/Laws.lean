module

public import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Defs

@[expose] public section

namespace Silmaril.Elgot.OrderedKleisli.Proofs

open CategoryTheory
open scoped MonoidalCategory

universe u

variable {m : Type u → Type u} [_root_.Monad m] [LawfulMonad m]

local notation "T" => ofTypeMonad m
local notation "J" => Kleisli.Adjunction.toKleisli T

private abbrev run {X Y : Kleisli T} (f : X ⟶ Y) (x : X.of) : m Y.of :=
  f.of x

private theorem comp_apply {X Y Z : Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.of) :
    run (f ≫ g) x = (run f x >>= fun y => run g y) := by
  change joinM ((fun y => run g y) <$> run f x) = _
  simp only [joinM, bind_map_left, id_eq]

private theorem whisker_left_apply (X : Type u) {A B : Type u}
    (g : (J).obj A ⟶ (J).obj B) (p : X × A) :
    run ((J).obj X ◁ g) p = ((fun b => (p.1, b)) <$> run g p.2) := rfl

private theorem whisker_right_apply {X Y : Type u}
    (f : (J).obj X ⟶ (J).obj Y) (A : Type u) (p : X × A) :
    run (f ▷ (J).obj A) p = ((fun y => (y, p.2)) <$> run f p.1) := by
  change Prod.swap <$> ((fun y => (p.2, y)) <$> run f p.1) = _
  rw [← comp_map]
  rfl

private theorem comp_pure_apply {X Y Z : Type u}
    (f : (J).obj X ⟶ (J).obj Y) (g : Y ⟶ Z) (x : X) :
    run (f ≫ (J).map g) x = ((fun y => g y) <$> run f x) := by
  rw [comp_apply]
  change (run f x >>= fun y => pure (g y)) = _
  exact bind_pure_comp _ _

private theorem map_apply {X Y : Type u} (f : X ⟶ Y) (x : X) :
    run ((J).map f) x = (pure (f x) : m Y) := rfl

variable [∀ A : Type u, Preorder (m A)]
variable (P : ParallelPairing m)

theorem bind_exchange_iff_join : BindExchange P ↔ JoinExchange P := by
  constructor
  · intro exchange A B x y
    exact exchange x y id id
  · intro exchange A B C D x y f g
    simpa only [← P.natural, bind_map_left, joinM, Function.comp_apply, id_eq, Prod.map] using
      (exchange (f <$> x) (g <$> y))

def ofParallelPairing (pair_mono : PairMonotone P) (exchange : BindExchange P) :
    FreydCategory.OrderedParallel J where
  tensor := tensor P
  tensor_mono hf hg p := pair_mono (hf p.1) (hg p.2)
  lax_comp := fun {_ _ _ _ _ _} f g h k p => by
    change run (tensor P f g ≫ tensor P h k) p ≤
      P.pair (run (f ≫ h) p.1) (run (g ≫ k) p.2)
    rw [comp_apply, comp_apply, comp_apply]
    exact exchange (run f p.1) (run g p.2) (run h) (run k)
  whiskerLeft := fun X {_ _} g => by
    change tensor P (𝟙 ((J).obj X)) g = 𝟙 _ ≫ (J).obj X ◁ g ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    apply Kleisli.hom_ext
    ext p
    change P.pair (pure p.1) (run g p.2) = run ((J).obj X ◁ g) p
    rw [whisker_left_apply]
    exact P.pair_pure_left p.1 (run g p.2)
  whiskerRight := fun {_ _} f A => by
    change tensor P f (𝟙 ((J).obj A)) = 𝟙 _ ≫ f ▷ (J).obj A ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    apply Kleisli.hom_ext
    ext p
    change P.pair (run f p.1) (pure p.2) = run (f ▷ (J).obj A) p
    rw [whisker_right_apply]
    exact P.pair_pure_right (run f p.1) p.2
  pure_pre f g h k := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P ((J).map f) ((J).map g) ≫ tensor P h k) p = _
    rw [comp_apply]
    change (P.pair (pure (f p.1)) (pure (g p.2)) >>=
      fun q => P.pair (run h q.1) (run k q.2)) =
      P.pair (run ((J).map f ≫ h) p.1) (run ((J).map g ≫ k) p.2)
    simp only [P.pure_pair, comp_apply, map_apply, pure_bind]
  pure_post f g h k := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P f g ≫ tensor P ((J).map h) ((J).map k)) p =
      P.pair (run (f ≫ (J).map h) p.1) (run (g ≫ (J).map k) p.2)
    rw [comp_apply, comp_pure_apply, comp_pure_apply]
    change (P.pair (run f p.1) (run g p.2) >>=
      fun q => P.pair (pure (h q.1)) (pure (k q.2))) = _
    simp only [P.pure_pair, bind_pure_comp]
    exact P.natural (fun y => h y) (fun b => k b) (run f p.1) (run g p.2)
  map_associator f g h := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P (tensor P f g) h ≫ (J).map (α_ _ _ _).hom) p =
      run ((J).map (α_ _ _ _).hom ≫ tensor P f (tensor P g h)) p
    rw [comp_pure_apply, comp_apply]
    change _ = pure (p.1.1, p.1.2, p.2) >>= fun q =>
      P.pair (run f q.1) (P.pair (run g q.2.1) (run h q.2.2))
    rw [pure_bind]
    exact P.assoc (run f p.1.1) (run g p.1.2) (run h p.2)
  map_braiding f g := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P f g ≫ (J).map (BraidedCategory.braiding _ _).hom) p =
      run ((J).map (BraidedCategory.braiding _ _).hom ≫ tensor P g f) p
    rw [comp_pure_apply, comp_apply]
    change _ = pure (p.2, p.1) >>= fun q => P.pair (run g q.1) (run f q.2)
    rw [pure_bind]
    exact P.swap (run f p.1) (run g p.2)
  map_leftUnitor f := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P (𝟙 _) f ≫ (J).map (λ_ _).hom) p =
      run ((J).map (λ_ _).hom ≫ f) p
    rw [comp_pure_apply, comp_apply]
    change _ = pure p.2 >>= run f
    rw [pure_bind]
    exact P.leftUnit (run f p.2)
  map_rightUnitor f := by
    apply Kleisli.hom_ext
    ext p
    change run (tensor P f (𝟙 _) ≫ (J).map (ρ_ _).hom) p =
      run ((J).map (ρ_ _).hom ≫ f) p
    rw [comp_pure_apply, comp_apply]
    change _ = pure p.1 >>= run f
    rw [pure_bind]
    exact P.rightUnit (run f p.1)

theorem ofParallelPairing_tensor (pair_mono : PairMonotone P) (exchange : BindExchange P)
    {X Y A B : Type u} (f : (J).obj X ⟶ (J).obj Y) (g : (J).obj A ⟶ (J).obj B) :
    (ofParallelPairing P pair_mono exchange).tensor f g = tensor P f g :=
  rfl

theorem comp_mono (bind_mono : BindMonotone (m := m)) {X Y Z : Kleisli T}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    f ≫ g ≤ f' ≫ g' := by
  intro x
  change run (f ≫ g) x ≤ run (f' ≫ g') x
  rw [comp_apply, comp_apply]
  exact bind_mono (hf x) hg

theorem par_apply (pair_mono : PairMonotone P) (exchange : BindExchange P)
    {R A B : Type u} (f : (J).obj R ⟶ (J).obj A) (g : (J).obj R ⟶ (J).obj B) (r : R) :
    ((ofParallelPairing P pair_mono exchange).par f g).of r = P.pair (f.of r) (g.of r) := by
  change run ((ofParallelPairing P pair_mono exchange).par f g) r = _
  rw [FreydCategory.OrderedParallel.par, comp_apply]
  change (pure (r, r) >>= fun p => P.pair (run f p.1) (run g p.2)) = _
  exact pure_bind _ _

end Silmaril.Elgot.OrderedKleisli.Proofs
