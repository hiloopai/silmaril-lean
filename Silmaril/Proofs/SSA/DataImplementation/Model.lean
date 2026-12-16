module

public import Silmaril.SSA.DataImplementation.Model.Defs

public section

namespace SSA.Ref.DataImplementation.Image.Proofs

open Nom Machine ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (F : Image S T) (J : Model 𝔸 T W)

theorem read_smul (A : S.Ty) (π : FinPerm 𝔸) (x : J.ty (F.ty A)) :
    F.read J A (π • x) = π • F.read J A x := by
  induction A with
  | base | unit | zero => rfl
  | prod A B i j => exact congrArg₂ Prod.mk (i x.1) (j x.2)
  | sum A B i j => cases x with
    | inl x => exact congrArg Sum.inl (i x)
    | inr x => exact congrArg Sum.inr (j x)

theorem pure_smul (p : S.POp) (π : FinPerm 𝔸) (a : TyDen (F.carrier J) (S.psrc p)) :
    F.pureOp J p (π • a) = π • F.pureOp J p a := by
  unfold pureOp
  rw [Values.inv_smul _ (read_smul F J _) π, ← read_smul]
  exact congrArg _ (J.val_smul π (F.pop p) ((), _))

theorem name_smul {A : T.Ty} (h : A = .base J.loc) (π : FinPerm 𝔸) (n : 𝔸) :
    (show J.ty A from h.symm ▸ J.ofName (π n)) =
      π • (show J.ty A from h.symm ▸ J.ofName n) := by
  subst A
  exact J.ofName_smul π n

variable {F J} {C : Calls F J} (d : F.Choice J C)

theorem choice_step (hm : J.mach.Equivariant) (w : W) :
    (F.pullback J C).step d.ch w =
      some {o | o = Res.mk ∅ (d.reply J.sched.l, w) ∨ o = Res.mk ∅ (d.reply J.sched.r, w)} := by
  change collapse J.M (implementation _ C d.ch) w = _
  erw [d.retained, recode_collapse (M := J.M) _ _ d.equivariant (withGhost_equivariant hm)]
  have e : collapse J.M (J.act J.sched.ch.kind J.sched.ch.arg) w =
      some {o | o = Res.mk ∅ (J.sched.l, w) ∨ o = Res.mk ∅ (J.sched.r, w)} :=
    collapse_op (J.sch.step_eq w) ⟨_, .inl rfl⟩
  erw [e, Option.map_some]
  apply congrArg some
  ext o
  constructor
  · rintro ⟨_, (rfl | rfl), rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩

end SSA.Ref.DataImplementation.Image.Proofs
