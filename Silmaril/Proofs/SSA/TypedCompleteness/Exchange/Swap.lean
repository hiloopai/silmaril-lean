module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Gather
public import Silmaril.SSA.TypedCompleteness.Permissive.Thms
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open SSA.TypedCompleteness.Proofs (realize_ren)
open SSA.TypedCompleteness.Chains

variable (v z : V Γ) {r : R N (X :: X :: Γ) A}

private theorem cell_wk : cell (N := N) v.wk = rightPost (cell v) := by
  apply Assn.ext
  rintro ⟨⟨⟨γ, x⟩, y⟩, a⟩
  change _ = (cell v).sat ((model N).renEnv Ren.wk.lift.lift (((γ, x), y), a))
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
  have e : (model N).val (v.wk (B := X)) (γ, x) = (model N).val v γ := by
    rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
  simp only [cell, e]

private theorem expand_pair (hr : Across r) :
    Eql (.op .alloc v (.op .alloc z.wk r)) (spread (cell v) (cell z) r) := by
  have h := (allocEq v (expand z.wk hr)).transReg (expand v (genAcross (cell z.wk) hr))
  rwa [cell_wk] at h

variable {t : Reg sig (X :: X :: Γ) (.arr A)} {L : LTyR (model N) Γ (.arr A)}
  {P : Assn (model N) Γ} {ε δ : Fx}

theorem permissive (ht : Chain (realize (model N) t)) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one)
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) := by
  have h : Across (realize (model N) t) := chain_across ht rfl
  have e := (expand_pair v z h).transReg ((commute (cell v) (cell z) _ h).transReg
    (expand_pair z v (across_ren h Ren.swap)).symmReg)
  rw [realize_ren] at e
  exact .effEq (.conseqEq e (fun _ _ _ => trivial)) rfl

theorem swap (ht : Chain (realize (model N) t))
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) (first v z t)) P ε))
    (hs : Der (specs N) (effects N) (.reg .part L (realize (model N) (second v z t)) P δ)) :
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) :=
  Permissive.change_exits hr hs (permissive v z ht)

theorem swap_iff (ht : Chain (realize (model N) t)) :
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) ↔
    Uniform L (realize (model N) (first v z t)) P ∧
    Uniform L (realize (model N) (second v z t)) P := by
  have left : Chain (realize (model N) (first v z t)) := .alloc _ (.alloc _ ht)
  have right : Chain (realize (model N) (second v z t)) :=
    .alloc _ (.alloc _ (realize_ren (N := N) t Ren.swap ▸ chain_ren ht Ren.swap))
  cases L
  exact ⟨fun h => ⟨necessary_eq left h, necessary_eq right h.symmReg⟩, fun ⟨hr, hs⟩ =>
    swap v z ht ((typing_iff left).mpr hr) ((typing_iff right).mpr hs)⟩

end SSA.TypedCompleteness.Exchange.Proofs
