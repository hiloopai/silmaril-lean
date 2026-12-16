module

public import Silmaril.SSA.AssertionPowerset.Requirement.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Requirement.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Req

universe u
variable {H X Y Z : Type u}

theorem loop_fix (c : X → Req H (Y ⊕ X)) (Q : Post H Y) (x : X) :
    loop c x Q = c x (Sum.elim Q (fun z => loop c z Q)) :=
  Proofs.loop_fix c Q x

theorem loop_unfold (c : X → Req H (Y ⊕ X)) (x : X) :
    loop c x = bind (c x) (Sum.elim pure (loop c)) :=
  Proofs.loop_unfold c x

theorem loop_greatest {c : X → Req H (Y ⊕ X)} {Q : Post H Y} {I : Post H X}
    (inv : ∀ x, I x ⊆ c x (Sum.elim Q I)) (x : X) : I x ⊆ loop c x Q :=
  Proofs.loop_greatest inv x

theorem loop_bind (c : X → Req H (Y ⊕ X)) (k : Y → Req H Z) (x : X) :
    bind (loop c x) k = loop (fun z => bind (c z)
      (Sum.elim (fun y => bind (k y) (fun w => pure (.inl w))) (fun v => pure (.inr v)))) x :=
  Proofs.loop_bind c k x

theorem loop_codiag (c : X → Req H ((Y ⊕ X) ⊕ X)) (x : X) :
    loop (loop c) x = loop (fun z => bind (c z) (fun a => pure (Sum.elim id Sum.inr a))) x :=
  Proofs.loop_codiag c x

theorem loop_uniform (c : X → Req H (Y ⊕ X)) (d : Z → Req H (Y ⊕ Z)) (j : X → Z)
    (h : ∀ x, bind (c x) (Sum.elim (fun y => pure (.inl y)) (fun z => pure (.inr (j z)))) =
      d (j x)) (x : X) : loop c x = loop d (j x) :=
  Proofs.loop_uniform c d j h x

/-- The structural precondition calculation obeys the original λ_lab equations,
including codiagonal and pure uniformity. -/
@[reducible] def indexed (H : Type u) : SSA.IndexedElgotFreyd.{u} (Type u) where
  Hom D X := D → Req H X
  reidx j f := fun d => f (j d)
  pure v := fun d => pure (v d)
  bind f g := fun d => bind (f d) (fun x => g (d, x))
  case f g := fun p => Sum.elim (fun x => f (p.1, x)) (fun y => g (p.1, y)) p.2
  abort := fun p => p.2.elim
  iter g := fun p => loop (fun x => g (p.1, x)) p.2
  reidx_id _ := rfl
  reidx_comp _ _ _ := rfl
  reidx_pure _ _ := rfl
  pure_bind _ _ := rfl
  bind_pure _ := rfl
  bind_assoc _ _ _ := rfl
  reidx_bind _ _ _ := rfl
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext {D X Y Z} f g hl hr := by
    apply funext; rintro ⟨d, x | y⟩
    · exact congrFun hl ((d, x) : D × X)
    · exact congrFun hr ((d, y) : D × Y)
  abort_ext _ _ := by funext ⟨_, e⟩; exact e.elim
  reidx_iter _ _ := rfl
  iter_fix g := funext fun p => loop_unfold (fun x => g (p.1, x)) p.2
  iter_bind g h := funext fun p => loop_bind (fun x => g (p.1, x)) (fun y => h (p.1, y)) p.2
  iter_codiag g := funext fun p => loop_codiag (fun x => g (p.1, x)) p.2
  iter_unif h g g' hyp := funext fun p => loop_uniform (fun x => g (p.1, x))
    (fun z => g' (p.1, z)) (fun x => h (p.1, x)) (fun x => congrFun hyp (p.1, x)) p.2

end Silmaril.SSA.AssertionPowerset.Req
