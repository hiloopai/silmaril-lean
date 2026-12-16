module

public import Silmaril.SSA.StrongIndexed.Thms
public import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Families of EEC† models

New pointwise construction over a product of value categories. All
contextual universal properties are those of Neel Krishnaswami's `SSA.Model`.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Families

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive StrongMonad StrongElgotMonad)

universe u v w
variable {ι : Type w} {V : ι → Type u} [∀ i, Category.{v} (V i)]
  [∀ i, CartesianMonoidalCategory (V i)]

scoped instance cartesian : CartesianMonoidalCategory (∀ i, V i) where
  toMonoidalCategory := Pi.monoidalCategory
  isTerminalTensorUnit := .ofUniqueHom (fun X i => toUnit (X i))
    (fun _ _ => funext fun _ => toUnit_unique _ _)
  fst X Y i := fst (X i) (Y i)
  snd X Y i := snd (X i) (Y i)
  fst_def X Y := funext fun i => SemiCartesianMonoidalCategory.fst_def (X i) (Y i)
  snd_def X Y := funext fun i => SemiCartesianMonoidalCategory.snd_def (X i) (Y i)
  tensorProductIsBinaryProduct _ _ := Limits.BinaryFan.IsLimit.mk _
    (fun f g i => lift (f i) (g i))
    (fun f g => funext fun i => lift_fst (f i) (g i))
    (fun f g => funext fun i => lift_snd (f i) (g i))
    (fun f g m hf hg => funext fun i => hom_ext (m i) (lift (f i) (g i))
      ((congrFun hf i).trans (lift_fst _ _).symm) ((congrFun hg i).trans (lift_snd _ _).symm))

variable [∀ i, Distributive (V i)]

scoped instance distributive : Distributive (∀ i, V i) where
  zero _ := Distributive.zero
  sum X Y i := Distributive.sum (X i) (Y i)
  inl X Y i := Distributive.inl (X i) (Y i)
  inr X Y i := Distributive.inr (X i) (Y i)
  case f g i := Distributive.case (f i) (g i)
  inl_case f g := funext fun i => Distributive.inl_case (f i) (g i)
  inr_case f g := funext fun i => Distributive.inr_case (f i) (g i)
  case_ext hl hr := funext fun i => Distributive.case_ext (congrFun hl i) (congrFun hr i)
  abort _ := Distributive.abort
  abort_ext {Δ _} f g := funext fun i => Distributive.abort_ext (Δ := Δ i) (f i) (g i)

/-- All enriched universal properties lift pointwise. -/
def model (M : ∀ i, Model (V i)) : Model (∀ i, V i) where
  Obj := ∀ i, (M i).Obj
  hom P Q i := (M i).hom (P i) (Q i)
  id P i := (M i).id (P i)
  comp f g i := (M i).comp (f i) (g i)
  reidx_comp u f g := funext fun i => (M i).reidx_comp (u i) (f i) (g i)
  id_comp f := funext fun i => (M i).id_comp (f i)
  comp_id f := funext fun i => (M i).comp_id (f i)
  assoc f g h := funext fun i => (M i).assoc (f i) (g i) (h i)
  I i := (M i).I
  R i := (M i).R
  prod P Q i := (M i).prod (P i) (Q i)
  pfst P Q i := (M i).pfst (P i) (Q i)
  psnd P Q i := (M i).psnd (P i) (Q i)
  pair f g i := (M i).pair (f i) (g i)
  pair_fst f g := funext fun i => (M i).pair_fst (f i) (g i)
  pair_snd f g := funext fun i => (M i).pair_snd (f i) (g i)
  pair_ext h k := funext fun i => (M i).pair_ext (congrFun h i) (congrFun k i)
  top i := (M i).top
  bang P i := (M i).bang (P i)
  top_ext f g := funext fun i => (M i).top_ext (f i) (g i)
  coprod P Q i := (M i).coprod (P i) (Q i)
  cinl P Q i := (M i).cinl (P i) (Q i)
  cinr P Q i := (M i).cinr (P i) (Q i)
  copair f g i := (M i).copair (f i) (g i)
  inl_copair f g := funext fun i => (M i).inl_copair (f i) (g i)
  inr_copair f g := funext fun i => (M i).inr_copair (f i) (g i)
  copair_ext h k := funext fun i => (M i).copair_ext (congrFun h i) (congrFun k i)
  empty i := (M i).empty
  init P i := (M i).init (P i)
  empty_ext f g := funext fun i => (M i).empty_ext (f i) (g i)
  pow A Q i := (M i).pow (A i) (Q i)
  ev A Q i := (M i).ev (A i) (Q i)
  cur g i := (M i).cur (g i)
  cur_ev g := funext fun i => (M i).cur_ev (g i)
  pow_ext h := funext fun i => (M i).pow_ext (congrFun h i)
  cop A P i := (M i).cop (A i) (P i)
  inn A P i := (M i).inn (A i) (P i)
  cocur g i := (M i).cocur (g i)
  inn_cocur g := funext fun i => (M i).inn_cocur (g i)
  cop_ext h := funext fun i => (M i).cop_ext (congrFun h i)

/-- Effects and iteration act separately at each index. -/
def elgot (T : ∀ i, StrongElgotMonad (V i)) : StrongElgotMonad (∀ i, V i) where
  obj X i := (T i).obj (X i)
  map f i := (T i).map (f i)
  map_id X := funext fun i => (T i).map_id (X i)
  map_comp f g := funext fun i => (T i).map_comp (f i) (g i)
  η := { app := fun X i => (T i).η.app (X i)
         naturality := fun _ _ f => funext fun i => (T i).η.naturality (f i) }
  μ := { app := fun X i => (T i).μ.app (X i)
         naturality := fun _ _ f => funext fun i => (T i).μ.naturality (f i) }
  assoc X := funext fun i => (T i).assoc (X i)
  left_unit X := funext fun i => (T i).left_unit (X i)
  right_unit X := funext fun i => (T i).right_unit (X i)
  str Δ X i := (T i).str (Δ i) (X i)
  str_naturality u f := funext fun i => (T i).str_naturality (u i) (f i)
  str_leftUnitor X := funext fun i => (T i).str_leftUnitor (X i)
  str_associator A B X := funext fun i => (T i).str_associator (A i) (B i) (X i)
  str_eta Δ X := funext fun i => (T i).str_eta (Δ i) (X i)
  str_mu Δ X := funext fun i => (T i).str_mu (Δ i) (X i)
  dagger f i := (T i).dagger (f i)
  fixpoint f := funext fun i => (T i).fixpoint (f i)
  naturality f g := funext fun i => (T i).naturality (f i) (g i)
  codiagonal f := funext fun i => (T i).codiagonal (f i)
  uniformity f g h eq := funext fun i => (T i).uniformity (f i) (g i) (h i) (congrFun eq i)
  strength Δ _ _ f := funext fun i => (T i).strength (Δ i) (f i)

end Silmaril.SSA.StrongIndexed.Families
