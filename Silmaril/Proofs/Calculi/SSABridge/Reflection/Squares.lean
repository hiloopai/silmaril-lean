module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/-! # Changing context, state and result in Krishnaswami's indexed presentation -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSA

universe u v w

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [SSA.Distributive V]
  {G H A A' B B' C C' : V}

def sumMap (a : A ⟶ A') (b : B ⟶ B') : A ⊕ₒ B ⟶ A' ⊕ₒ B' :=
  Distributive.desc (a ≫ Distributive.inl _ _) (b ≫ Distributive.inr _ _)

@[simp] theorem sumMap_id : sumMap (𝟙 A) (𝟙 B) = 𝟙 _ :=
  Distributive.desc_ext (by simp [sumMap]) (by simp [sumMap])

variable (K : IndexedElgotFreyd.{w} V)

/-- A common computation followed by a value map, or reindex the
original computation along a value map of inputs. -/
def Square (u : G ⟶ H) (a : A ⟶ A') (f : K.Hom G A) (g : K.Hom H A') : Prop :=
  K.comp f (K.pure a) = K.reidx u g

variable {K} {u : G ⟶ H} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}

namespace Square

theorem pure {f : G ⟶ A} {g : H ⟶ A'} (h : f ≫ a = u ≫ g) :
    Square K u a (K.pure f) (K.pure g) := by
  rw [Square, ← K.pure_comp_pure, h, K.reidx_pure]

theorem reidx {X Y : V} {r : X ⟶ Y} {s : X ⟶ G} {t : Y ⟶ H}
    {f : K.Hom G A} {g : K.Hom H A'} (h : Square K u a f g) (e : s ≫ u = r ≫ t) :
    Square K r a (K.reidx s f) (K.reidx t g) := by
  unfold Square at h ⊢
  rw [← K.reidx_comp_left, h, ← K.reidx_comp, e, K.reidx_comp]

theorem bind {f : K.Hom G A} {g : K.Hom H A'}
    {l : K.Hom (G ⊗ A) B} {r : K.Hom (H ⊗ A') B'}
    (h : Square K u a f g) (k : Square K (u ⊗ₘ a) b l r) :
    Square K u b (K.bind f l) (K.bind g r) := by
  unfold Square at *
  rw [K.bind_comp, k, K.reidx_bind, ← h, K.comp_pure, K.bind_assoc,
    K.pure_bind, ← K.reidx_comp, ← K.reidx_comp]
  congr 2
  ext <;> simp

theorem cases {f : K.Hom (G ⊗ A) C} {g : K.Hom (H ⊗ A') C'}
    {l : K.Hom (G ⊗ B) C} {r : K.Hom (H ⊗ B') C'}
    (h : Square K (u ⊗ₘ a) c f g) (k : Square K (u ⊗ₘ b) c l r) :
    Square K (u ⊗ₘ sumMap a b) c (K.case f l) (K.case g r) := by
  unfold Square at *
  apply K.case_ext
  · rw [K.reidx_comp_left, K.inl_case, h, ← K.reidx_comp,
      show G ◁ Distributive.inl A B ≫ (u ⊗ₘ sumMap a b) =
        (u ⊗ₘ a) ≫ H ◁ Distributive.inl A' B' by ext <;> simp [sumMap],
      K.reidx_comp, K.inl_case]
  · rw [K.reidx_comp_left, K.inr_case, k, ← K.reidx_comp,
      show G ◁ Distributive.inr A B ≫ (u ⊗ₘ sumMap a b) =
        (u ⊗ₘ b) ≫ H ◁ Distributive.inr A' B' by ext <;> simp [sumMap],
      K.reidx_comp, K.inr_case]

private theorem map_result (f : K.Hom (G ⊗ A) (B ⊕ₒ A)) (b : B ⟶ B') :
    K.comp (K.iter f) (K.pure b) = K.iter (K.comp f (K.pure (sumMap b (𝟙 A)))) := by
  have e := K.iter_bind f (K.pure (snd G B ≫ b))
  simp only [K.reidx_pure, whiskerRight_snd_assoc, K.pure_bind_pure, lift_snd_assoc,
    Category.assoc, K.case_pure] at e
  simpa only [K.comp_pure, sumMap, Category.id_comp, IndexedElgotFreyd.snd_comp_desc] using e

/-- Change the result by naturality, the parameter by reindexing and
the state by pure uniformity. No cancellation of the state map is needed. -/
theorem iter {f : K.Hom (G ⊗ A) (B ⊕ₒ A)} {g : K.Hom (H ⊗ A') (B' ⊕ₒ A')}
    (h : Square K (u ⊗ₘ a) (sumMap b a) f g) :
    Square K (u ⊗ₘ a) b (K.iter f) (K.iter g) := by
  unfold Square at *
  have e : u ⊗ₘ a = lift (fst G A) (snd G A ≫ a) ≫ (u ▷ A') := by ext <;> simp
  rw [map_result, e, K.reidx_comp, K.reidx_iter]
  apply K.iter_unif
  rw [← K.reidx_comp, ← e, ← h, K.case_pure]
  simp only [Category.assoc, whiskerRight_snd_assoc, ← IndexedElgotFreyd.snd_comp_desc,
    ← K.comp_pure, K.comp_assoc, ← K.pure_comp_pure]
  congr 2
  apply Distributive.desc_ext <;> simp [sumMap]

end Square
end Silmaril.Calculi.SSABridge.Proofs.Reflection
