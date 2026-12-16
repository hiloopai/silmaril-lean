module

public import Silmaril.SSA.SameBaseConsequence.Pure
public import Silmaril.SSA.CalculusInstitution.KleisliImageTheory

/-! # Separation of distinct values by Freyd computations on Set -/

public section

namespace Silmaril.Proofs.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage Silmaril.SSA.SameBaseConsequence

universe u w
variable (K : IndexedElgotFreyd.{w} (Type u))

/-- A collision of pure maps at even one input identifies the two
switch tags in every context, hence identifies arbitrary branch bodies. -/
theorem pure_injective (h : ¬ Thin K) (X Y : Type u) :
    Function.Injective (K.pure (Δ := X) (A := Y)) := by
  classical
  intro f g eq
  apply ConcreteCategory.hom_ext
  intro x
  by_contra ne
  apply h
  intro D A
  constructor
  intro a b
  let U := 𝟙_ (Type u)
  let c : D ⟶ X := ↾fun _ => x
  let t : Y ⟶ U ⊕ₒ U := ↾fun y => if f x = y then Sum.inl .unit else Sum.inr .unit
  have l : c ≫ f ≫ t = toUnit D ≫ Distributive.inl U U := by
    apply ConcreteCategory.hom_ext
    intro d
    exact ite_eq_left rfl
  have r : c ≫ g ≫ t = toUnit D ≫ Distributive.inr U U := by
    apply ConcreteCategory.hom_ext
    intro d
    exact ite_eq_right ne
  have tags := congrArg (fun z => K.reidx c (K.comp z (K.pure t))) eq
  rw [← K.pure_comp_pure, ← K.pure_comp_pure, K.reidx_pure, K.reidx_pure, l, r] at tags
  have bodies := congrArg (fun z => K.bind z (K.case (K.reidx (fst D U) a) (K.reidx (fst D U) b))) tags
  dsimp only [U] at bodies
  simpa only [IndexedFreyd.pure_bind, IndexedFreyd.lift_inl_case, IndexedFreyd.lift_inr_case,
    IndexedFreyd.reidx_reidx, lift_fst, IndexedFreyd.reidx_id] using bodies

variable {S : Sig}

theorem sat_grade (I : Categorical (Type u) S) (h : ¬ Thin I.bg) (p : Sentence (direct .pure) S) :
    (((Freyd.iter .pure).categoricalIsos (Type u)).room S).Sat I p ↔
      ((Freyd.pure.categoricalIsos (Type u)).room S).Sat I p := by
  let J := (I.restrict p.link).interp
  change J.interp p.equation.lhs = J.interp p.equation.rhs ↔ J.interpP _ = J.interpP _
  rw [J.interp_pure, J.interp_pure]
  exact (pure_injective I.bg h _ _).eq_iff

theorem monadic_grade_to_value {Γ : Set (Sentence (direct .pure) S)} {p : Sentence (direct .pure) S}
    (a : (((Freyd.iter .pure).monadicIsos (Type u)).room S).Entails Γ p) :
    ((Freyd.pure.{u,u,u+1}.categoricalIsos (Type u)).room S).Entails Γ p := by
  intro I b
  let J := loopModel I TypeModel.rel
  have h q := (sat_grade J rel_not_thin q).trans (pure_sat_loopModel I TypeModel.rel q)
  apply (h p).mp
  exact (monadic_entails_iff (iter_invariant (Type u) .pure) Γ p).mp a J rel_representable
    (fun q hq => (h q).mpr (b q hq))

theorem value_to_grade {Γ : Set (Sentence (direct .pure) S)} {p : Sentence (direct .pure) S}
    (a : ((Freyd.pure.{u,u,u+1}.categoricalIsos (Type u)).room S).Entails Γ p) :
    (((Freyd.iter.{u,u,u+1} .pure).categoricalIsos (Type u)).room S).Entails Γ p := by
  intro I b
  by_cases h : Thin I.bg
  · exact (h _ _).elim _ _
  · exact (sat_grade I h p).mpr (a I (fun q hq => (sat_grade I h q).mp (b q hq)))

end Silmaril.Proofs.SSA.SameBaseConsequence
