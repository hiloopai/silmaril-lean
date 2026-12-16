module

public import Silmaril.SSA.DataImplementation.Model.Defs

import Silmaril.Proofs.SSA.DataImplementation.Model

/-! Construct a source interpretation from the target alone. -/

@[expose] public section

namespace SSA.Ref.DataImplementation.Image

open Nom Machine ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (F : Image S T) (J : Model 𝔸 T W)

theorem read_smul (A : S.Ty) (π : FinPerm 𝔸) (x : J.ty (F.ty A)) :
    F.read J A (π • x) = π • F.read J A x :=
  Proofs.read_smul F J A π x

theorem pure_smul (p : S.POp) (π : FinPerm 𝔸) (a : TyDen (F.carrier J) (S.psrc p)) :
    F.pureOp J p (π • a) = π • F.pureOp J p a :=
  Proofs.pure_smul F J p π a

theorem name_smul {A : T.Ty} (h : A = .base J.loc) (π : FinPerm 𝔸) (n : 𝔸) :
    (show J.ty A from h.symm ▸ J.ofName (π n)) =
      π • (show J.ty A from h.symm ▸ J.ofName n) :=
  Proofs.name_smul J h π n

variable {F J} {C : Calls F J} (d : F.Choice J C)

theorem choice_step (hm : J.mach.Equivariant) (w : W) :
    (F.pullback J C).step d.ch w =
      some {o | o = Res.mk ∅ (d.reply J.sched.l, w) ∨ o = Res.mk ∅ (d.reply J.sched.r, w)} :=
  Proofs.choice_step d hm w

/-- A retained binary choice supplies the scheduler required by the port. -/
noncomputable def Choice.scheduler (d : F.Choice J C) (hm : J.mach.Equivariant) :
    (F.pullback J C).Sched where
  ch := d.ch
  l := d.reply J.sched.l
  r := d.reply J.sched.r
  ne h := J.sched.ne (d.reply.injective h)
  fix_ch := d.fixed
  fix_res π b := by
    obtain ⟨x, rfl⟩ := d.reply.surjective b
    rw [← d.equivariant, J.sched.fix_res]
  step_eq := choice_step d hm

variable (F J C) (loc : S.Base) (fixed : F.base loc = .base J.loc)
  (sched : (F.pullback J C).Sched)

/-- Data at their images, shared states and names, and pulled-back steps.
Sequential outcomes do not depend on the choice of scheduler. -/
noncomputable abbrev reduct : Model 𝔸 S W where
  base := F.carrier J
  pop := F.pureOp J
  pop_smul := pure_smul F J
  loc := loc
  ofName n := show J.ty (F.base loc) from fixed.symm ▸ J.ofName n
  ofName_smul := name_smul J fixed
  mach := F.pullback J C
  sched := sched

/-- Canonical comparison at the chosen images. No bijection of sort names is required. -/
noncomputable abbrev values : Values F (F.reduct J C loc fixed sched) J where
  base _ := .refl _
  equivariant _ _ _ := rfl
  loc := fixed
  name _ := rfl
  pop p x := by
    change F.read J (S.ptrg p) _ = F.pureOp J p (F.read J (S.psrc p) x)
    rw [pureOp, Equiv.symm_apply_apply]

theorem reduct_machine : (F.reduct J C loc fixed sched).mach =
    (F.values J C loc fixed sched).machine C := rfl

end SSA.Ref.DataImplementation.Image
