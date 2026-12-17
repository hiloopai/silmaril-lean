module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Model.Thms

/-! # Pointwise stabilizers in the standard SC model

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop.Proofs
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

open Designated.SC.Std
variable {A : Type} [DecidableEq A] [Infinite A]

private theorem rigid_name : Rigid A A := by
  intro π x e a ha
  rw [supp_name, Finset.mem_singleton] at ha
  exact ha ▸ e

private theorem rigid_val : Rigid A (Val A) := by
  rintro π (n | x) e a ha
  · rw [Val.supp_num] at ha
    exact (Finset.notMem_empty a ha).elim
  · rw [Val.supp_name, Finset.mem_singleton] at ha
    exact ha ▸ Val.name.inj e

private theorem rigid_sum {X Y : Type} [Nominal A X] [Nominal A Y] (hx : Rigid A X) (hy : Rigid A Y) :
    Rigid A (X ⊕ Y) := by
  rintro π (x | y) e a ha
  · rw [supp_inl] at ha
    exact hx _ _ (Sum.inl.inj e) _ ha
  · rw [supp_inr] at ha
    exact hy _ _ (Sum.inr.inj e) _ ha

theorem rigid_std_ty (t : SSA.Std.sigD16.Ty) : Rigid A ((model A).ty t) := by
  induction t with
  | base b => cases b <;> first | exact rigid_name | exact rigid_val
  | zero => exact fun _ x => x.elim
  | unit =>
    intro π x _ a ha
    rw [supp_unit] at ha
    exact (Finset.notMem_empty a ha).elim
  | prod b c hb hc =>
    rintro π ⟨x, y⟩ h a ha
    rw [supp_prod] at ha
    exact (Finset.mem_union.mp ha).elim (hb π x (congrArg Prod.fst h) a) (hc π y (congrArg Prod.snd h) a)
  | sum b c hb hc => exact rigid_sum hb hc

theorem rigid_std_lab (l : SSA.Std.sigD16.LTy) : Rigid A ((model A).lab l) := by
  induction l with
  | arr t => exact rigid_std_ty t
  | top => exact fun _ x => x.elim
  | prod l k hl hk => exact rigid_sum hl hk

end SSA.Pool.VariantLoop.Proofs
