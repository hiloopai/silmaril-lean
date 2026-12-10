module

public import Silmaril.Logic.HOLLight.Shallow.Thms

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Proofs

open HOLLight
universe u

public theorem comparator_iff {X : Type} (D : Carrier.{u}) (e : X ≃ D.val) (cmp : X → X → Bool) :
    (fun x y => ULift.up (cmp (e.symm x) (e.symm y))) = Carrier.eq D ↔
      ∀ x y, cmp x y = true ↔ x = y := by
  constructor
  · intro h x y
    have k := congrFun (congrFun h (e x)) (e y)
    simp only [Equiv.symm_apply_apply] at k
    exact (iff_of_eq (congrArg Carrier.Truth k)).trans
      ((Carrier.truth_eq _ _).trans e.apply_eq_iff_eq)
  · intro h
    funext x y
    exact Carrier.bool_ext ((h _ _).trans (e.symm.apply_eq_iff_eq.trans (Carrier.truth_eq _ _).symm))

public theorem components {A B : Carrier.{u}} {f : A → A → Carrier.bool.{u}}
    {g : B → B → Carrier.bool.{u}}
    (law : ∀ a x b y, Carrier.Truth (f a x) ∧ Carrier.Truth (g b y) ↔ a = x ∧ b = y) :
    f = Carrier.eq A ∧ g = Carrier.eq B := by
  obtain ⟨a₀⟩ := A.property
  obtain ⟨b₀⟩ := B.property
  obtain ⟨ha, hb⟩ := (law a₀ a₀ b₀ b₀).mpr ⟨rfl, rfl⟩
  constructor
  · funext a x
    apply Carrier.bool_ext
    simpa only [hb, eq_self, and_true, Carrier.truth_eq] using law a x b₀ b₀
  · funext b y
    apply Carrier.bool_ext
    simpa only [ha, eq_self, true_and, Carrier.truth_eq] using law a₀ a₀ b y

end Silmaril.Logic.Lem.ToIsabelle.Basic.Proofs
