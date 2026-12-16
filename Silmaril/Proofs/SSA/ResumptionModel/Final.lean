module

public import Silmaril.Proofs.SSA.ResumptionModel.Code

/-! The quotient of pointed systems by stable identifications is terminal.
The small code permits this construction in the universe of the original systems. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Profile 𝔸} {C : Rule D Fml X}

attribute [local instance] small_behavior

private abbrev Carrier (C : Rule D Fml X) := Shrink.{u} (Behavior C)

private noncomputable def put (a : Point C) : Carrier C :=
  equivShrink _ (Quot.mk _ a)

private theorem put_surjective : Function.Surjective (put (C := C)) := by
  intro x
  obtain ⟨⟨a⟩, rfl⟩ := (equivShrink.{u} (Behavior C)).surjective x
  exact ⟨a, rfl⟩

private theorem put_eq {a b : Point C} (h : Related a b) : put a = put b :=
  congrArg (equivShrink _) (Quot.sound h)

private noncomputable def lift {T : Type u} (f : Point C → T) (h : ∀ a b, Related a b → f a = f b)
    (x : Carrier C) := Quot.lift f h ((equivShrink _).symm x)

private theorem lift_put {T : Type u} (f : Point C → T) (h : ∀ a b, Related a b → f a = f b)
    (a : Point C) : lift f h (put a) = f a := by
  unfold lift put
  rw [Equiv.symm_apply_apply]

private noncomputable def perm (π : FinPerm 𝔸) : Carrier C → Carrier C :=
  lift (fun a => put (shift π a)) (fun a b h => put_eq (stable_related.1 a b h π))

private theorem perm_put (π : FinPerm 𝔸) (a : Point C) :
    perm π (put a) = put (shift π a) := lift_put _ _ _

private noncomputable instance : Nominal 𝔸 (Carrier C) where
  smul := perm
  one_smul x := by
    obtain ⟨a, rfl⟩ := put_surjective x
    change perm 1 (put a) = _
    simp [perm_put, shift]
  mul_smul π σ x := by
    obtain ⟨a, rfl⟩ := put_surjective x
    change perm (π * σ) (put a) = perm π (perm σ (put a))
    simp [perm_put, shift, mul_smul]
  exists_supports x := by
    obtain ⟨a, rfl⟩ := put_surjective x
    refine ⟨supp a.2, fun π h => ?_⟩
    change perm π (put a) = _
    simp [perm_put, shift, supp_supports a.2 π h]

private noncomputable def fold (A : System C) : Arrow 𝔸 A.Y (Carrier C) :=
  ⟨fun x => put ⟨A, x⟩, fun π x => (perm_put π ⟨A, x⟩).symm⟩

private noncomputable def next : Carrier C → View D Fml X (Carrier C) :=
  lift (fun a => (a.1.next a.2).map (fold a.1))
    (stable_related.2 _ fold (fun _ _ h => put_eq h))

private theorem next_fold (A : System C) (x : A.Y) :
    next (fold A x) = (A.next x).map (fold A) := lift_put _ _ ⟨A, x⟩

private noncomputable def last (C : Rule D Fml X) : System C where
  Y := Carrier C
  next := next
  bound x i := by
    obtain ⟨⟨A, a⟩, rfl⟩ := put_surjective x
    change Bounded _ (next (fold A a) i).ex
    rw [next_fold]
    exact bounded_map _ (A.bound a i)
  legal x := by
    obtain ⟨⟨A, a⟩, rfl⟩ := put_surjective x
    change C.holds fun π => next (π • fold A a)
    simp only [← MulActionHom.map_smul, next_fold]
    exact C.image _ _ (A.legal a)

private theorem along {A B : System C} (f : Arrow 𝔸 A.Y B.Y) (hf : Commutes A B f) (x : A.Y) :
    fold A x = fold B (f x) := by
  let R := fun a b : Point C => ∃ z, a = ⟨A, z⟩ ∧ b = ⟨B, f z⟩
  refine put_eq ⟨R, ?_, x, rfl, rfl⟩
  constructor
  · rintro _ _ ⟨z, rfl, rfl⟩ π
    exact ⟨π • z, rfl, congrArg (Sigma.mk B) (f.map_smul π z).symm⟩
  · rintro T _ h hh _ _ ⟨z, rfl, rfl⟩
    have e : h A = (h B).comp f := MulActionHom.ext (fun y => hh _ _ ⟨y, rfl, rfl⟩)
    change (A.next z).map (h A) = (B.next (f z)).map (h B)
    rw [hf, e, View.map_comp]

theorem exists_final (C : Rule D Fml X) : ∃ B : System C, IsFinal B := by
  have self (x : Carrier C) : fold (last C) x = x := by
    obtain ⟨⟨A, a⟩, rfl⟩ := put_surjective x
    exact (along (B := last C) (fold A) (next_fold A) a).symm
  refine ⟨last C, fun A => ⟨fold A, next_fold A, fun f hf => ?_⟩⟩
  exact MulActionHom.ext (fun x => (self (f x)).symm.trans (along f hf x).symm)

end Silmaril.SSA.ResumptionModel.Proofs
