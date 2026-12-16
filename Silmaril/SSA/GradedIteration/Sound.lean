module

public import Silmaril.SSA.GradedIteration.Structure
public import Silmaril.SSA.GradedIteration.Filtration
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms
import Silmaril.Proofs.SSA.GradedIteration.Sound

/-! # Soundness of both effect bounds in a filtered source model -/

public section

namespace SSA.GradedIteration

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w g
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Type g} [SemilatticeSup G] [OrderBot G] {S : Sig} {K : IndexedElgotFreyd.{w} V}

variable {c : ClosureOperator G} (F : Filtration K c)

/-- An equivalent continuation specification. A suffix of grade b gives
a total budget of a ⊔ b. Testing with the identity suffix is complete. -/
theorem Filtration.continuations_iff {X Y : V} (a : G) (f : K.Hom X Y) :
    F.allowed a f ↔ ∀ (b : G) (Z : V) (k : K.Hom (X ⊗ Y) Z),
      F.allowed b k → F.allowed (a ⊔ b) (K.bind f k) := by
  refine ⟨fun hf _ _ _ hk => F.sequence hf hk, fun h => ?_⟩
  simpa only [sup_bot_eq, K.bind_pure] using h ⊥ Y _ (F.pure ⊥ (snd X Y))

namespace Grades

variable (d : Grades S G) (F : Filtration K d.loop) (I : Interp S K)
  (cost : ∀ f, F.allowed (d.cost f) (I.eop f))
  {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L M : S.LTy}

include cost

theorem direct_sound (a : Tm S ε Γ A) : F.allowed (d.direct a) (I.interp a) :=
  Silmaril.Proofs.SSA.GradedIteration.direct_sound d F I cost a

/-- A label of type M in stoup L is a computation *from* |M| *to* |L|. -/
theorem label_sound (t : Lbl S Γ L M) : F.allowed (d.control t) (I.interpL t) := by
  rw [← I.interp_D_lbl, ← d.direct_D]
  exact d.direct_sound F I cost t.D

theorem region_sound (r : Reg S Γ L) : F.allowed (d.control r) (I.interpL r) := by
  rw [← I.interp_D_reg, ← d.direct_D]
  exact d.direct_sound F I cost r.D

theorem continuation_sound (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) :
    F.allowed (d.direct a ⊔ d.control r) (I.interpL (a.C r)) :=
  F.mono (d.control_C a r) (d.region_sound F I cost (a.C r))

end Grades
end SSA.GradedIteration
