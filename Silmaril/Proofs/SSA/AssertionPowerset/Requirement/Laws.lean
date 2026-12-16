module

public import Silmaril.SSA.AssertionPowerset.Requirement.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Req.Proofs

universe u
variable {H X Y Z : Type u}

theorem loop_fix (c : X → Req H (Y ⊕ X)) (Q : Post H Y) (x : X) :
    loop c x Q = c x (Sum.elim Q (fun z => loop c z Q)) :=
  congrFun (step c Q).map_gfp.symm x

theorem loop_unfold (c : X → Req H (Y ⊕ X)) (x : X) :
    loop c x = bind (c x) (Sum.elim pure (loop c)) := by
  apply DFunLike.ext
  intro Q
  rw [loop_fix]
  apply congrArg (c x)
  funext z
  cases z <;> rfl

theorem loop_greatest {c : X → Req H (Y ⊕ X)} {Q : Post H Y} {I : Post H X}
    (inv : ∀ x, I x ⊆ c x (Sum.elim Q I)) (x : X) : I x ⊆ loop c x Q :=
  (step c Q).le_gfp inv x

theorem loop_bind (c : X → Req H (Y ⊕ X)) (k : Y → Req H Z) (x : X) :
    bind (loop c x) k = loop (fun z => bind (c z)
      (Sum.elim (fun y => bind (k y) (fun w => pure (.inl w))) (fun v => pure (.inr v)))) x := by
  apply DFunLike.ext
  intro Q
  apply congrArg (fun (f : Post H X →o Post H X) => f.gfp x)
  apply DFunLike.ext
  intro I
  funext z
  apply congrArg (c z)
  funext a
  cases a <;> rfl

theorem loop_codiag (c : X → Req H ((Y ⊕ X) ⊕ X)) (x : X) :
    loop (loop c) x = loop (fun z => bind (c z) (fun a => pure (Sum.elim id Sum.inr a))) x := by
  apply DFunLike.ext
  intro Q
  let f : Post H X →o Post H X →o Post H X :=
    (step c).comp ⟨fun I => Sum.elim Q I, fun _ _ h z => by cases z <;> first | rfl | apply h⟩
  change (OrderHom.gfp.comp f).gfp x = _
  rw [OrderHom.gfp_gfp]
  apply congrArg (fun (f : Post H X →o Post H X) => f.gfp x)
  apply DFunLike.ext
  intro I
  funext z
  apply congrArg (c z)
  funext a
  cases a <;> rfl

theorem loop_uniform (c : X → Req H (Y ⊕ X)) (d : Z → Req H (Y ⊕ Z)) (j : X → Z)
    (h : ∀ x, bind (c x) (Sum.elim (fun y => pure (.inl y)) (fun z => pure (.inr (j z)))) =
      d (j x)) (x : X) : loop c x = loop d (j x) := by
  apply DFunLike.ext
  intro Q
  have sq (z : X) (J : Post H Z) : c z (Sum.elim Q (J ∘ j)) = d (j z) (Sum.elim Q J) := by
    rw [← h]
    apply congrArg (c z)
    funext a
    cases a <;> rfl
  apply le_antisymm
  · let J : Post H Z := fun z => {a | ∃ v, j v = z ∧ a ∈ loop c v Q}
    have inv (z : Z) : J z ⊆ d z (Sum.elim Q J) := by
      rintro a ⟨v, rfl, ha⟩
      rw [← sq]
      rw [loop_fix] at ha
      refine (c v).mono ?_ ha
      rintro (y | z)
      · rfl
      · exact fun _ hz => ⟨z, rfl, hz⟩
    exact fun _ hx => loop_greatest inv (j x) ⟨x, rfl, hx⟩
  · let J : Post H Z := fun z => loop d z Q
    have inv (z : X) : (J ∘ j) z ⊆ c z (Sum.elim Q (J ∘ j)) := by
      rw [sq]
      exact (loop_fix d Q (j z)).le
    exact loop_greatest inv x

end Silmaril.SSA.AssertionPowerset.Req.Proofs
