module

public import Silmaril.Logic.Hoare.Implementation.Frame

public section

namespace Silmaril.Logic.Hoare.Implementation.Proofs

open Fragment Silmaril.Logic.Hoare.Function Separation

universe u

theorem sim_carry {A : Type*} {B F : Type u} [Nonempty F] (s : A → Behavior B) :
    Simulation (saved A B F) s (carry s) := by
  apply simulation_iff.mpr
  constructor
  · obtain ⟨z⟩ := ‹Nonempty F›
    exact fun a => ⟨(a, z), rfl⟩
  intro f n p q v
  apply ((saved A B F).all_lower_iff _ p q f n).mpr
  rintro a ha ⟨x, z⟩ rfl
  apply (Behavior.all_bind ..).mpr
  refine Behavior.all_mono _ f n ?_ (v x ha)
  intro b hb
  apply (Behavior.all_done ..).mpr
  refine ⟨⟨b, rfl⟩, fun b' e => ?_⟩
  have eq : b = b' := congrArg Prod.fst e
  exact eq ▸ hb

variable {S T : Resource} {X Y : Type} {π : T.carrier → S.carrier} {ret : Y → X}
    {s : S.carrier → Behavior (X × S.carrier)} {t : T.carrier → Behavior (Y × T.carrier)}

theorem map_sep
    (h : Simulation (projected π (fun _ y b => b = Prod.map ret π y)) s t)
    (hp : Transport.PreservesSep S T π) (f n : Prop)
    (p frame : Set S.carrier) (q : S.carrier → X → Set S.carrier)
    (v : ∀ a ∈ S.sep p frame, (s a).all f n (fun b => b.2 ∈ S.sep (q a b.1) frame)) :
    ∀ x ∈ T.sep (π ⁻¹' p) (π ⁻¹' frame),
      (t x).all f n (fun y => y.2 ∈ T.sep (π ⁻¹' q (π x) (ret y.1)) (π ⁻¹' frame)) := by
  intro x hx
  rw [← hp] at hx
  have m := h.map_all f n _ _ v x ⟨π x, rfl, hx⟩
  refine Behavior.all_mono _ f n ?_ m
  intro y hy
  rw [← hp]
  exact (hy (π x) rfl hx).2 (Prod.map ret π y) rfl

theorem saved_accepts {A B F : Type*} (x : A × F) (y : B × F) (q : B → Prop) :
    (saved A B F).accepts x.1 q x y ↔ q y.1 ∧ y.2 = x.2 := by
  constructor
  · rintro ⟨⟨b, rfl⟩, test⟩
    exact ⟨test b rfl, rfl⟩
  · rintro ⟨hq, e⟩
    refine ⟨⟨y.1, Prod.ext rfl e⟩, ?_⟩
    rintro b rfl
    exact hq

end Silmaril.Logic.Hoare.Implementation.Proofs
