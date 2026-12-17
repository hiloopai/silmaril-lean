module

public import Silmaril.Proofs.SSA.PendingJoins.Cell
public import Silmaril.SSA.HeapInterference.Runs

/-! Lift the handoff equations through allocation and a typed continuation. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.PendingJoins.Arguments
open Cell

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {k : sig.LTy} {F : CAssn (thr N) Γ} {L : LTyR (thr N).parts Γ k}
  {r s : CTm (thr N) Γ k .reg} {ε : Fx}

private theorem alloc_owns (P : CAssn T Γ) :
    ((liftA T (((specs N).sp .alloc).postAt (numT 0) .unit)).star P.wk).Entails
      ((owns (.var .z)).star P.wk) := by
  rw [alloc_postAt_num]
  exact star_mono (liftA_mono (fun _ _ h => ⟨_, h⟩)) (entails_refl _)

private theorem allocate {u : CTm T (loc :: Γ) k .reg}
    (h : D (.reg .part L.wk u ((owns (.var .z)).star F.wk) Fx.none)) :
    D (.reg .part L (.op .alloc (numT 0) u) F Fx.none) := by
  have d := CDer.op (𝓔 := eff N) (Sg := specs N) (f := SEOp.alloc) (ε := Fx.none)
    (L := L) (F := F) .part (numT 0) .unit (.conseq _ h (alloc_owns F))
  rw [alloc_preAt, liftA_emp, Std.emp_star] at d
  exact .subEffectReg _ d (Fx.le_none _)

theorem withCell_type (side : Frees) (h : D (.reg .part L r F ε)) :
    D (.reg .part L (withCell side r) F Fx.none) := by
  have d : D (.reg .part L r F Fx.none) := .subEffectReg _ h (Fx.le_none _)
  apply allocate
  exact .sletReg _ (.lam _ ((d.wk' ax_substClosed loc).wk' ax_substClosed .unit))
    (handoff_type side _ _)

theorem cancel (side : Frees) (h : D (.reg .part L r F ε)) :
    D (.eqReg true L (withCell side r) r F) := by
  have d : D (.reg .part L r F Fx.none) := .subEffectReg _ h (Fx.le_none _)
  have g : D (.reg .part L.wk (r.wk (A := loc)) F.wk Fx.none) := d.wk' ax_substClosed loc
  have t : D (.lab .part L.wk (.lam r.wk.wk) (done (F.wk (A := loc)))) :=
    .lam _ (g.wk' ax_substClosed .unit)
  let x : Arg (loc :: Γ) := .var .z
  have j := CDer.transReg (.congSletReg (.reflLab t) (handoff_eq side x F.wk)) (then_clear x r.wk g)
  have e := CDer.congOp (Sg := specs N) (𝓔 := eff N) (f := SEOp.alloc) (L := L) (F := F)
    (numT 0) .unit (.eqConseq j (alloc_owns F))
  rw [alloc_preAt, liftA_emp, Std.emp_star] at e
  exact .transReg e (.law' (.ax (.allocFree (numT 0) r)) (allocate (free_ty x (g.wk' ax_substClosed .unit))) h)

theorem blocked_iff (l : Arg Γ) (γ : (model N).env Γ) (w : Heap N) :
    (model N).Mt.step (inhaleA (.unit : sig.Ty) (((ptAny l).wk (A := .unit)).fam γ)) w = some ∅ ↔
      (model N).val l γ ∈ w.dom := by
  rw [fam_ptAny_wk]
  let a := (model N).val l γ
  refine ⟨fun h => ?_, HeapInterference.inhale_empty _ none w⟩
  by_contra hn
  rw [Machine.withGhostT_step_inhale] at h
  change some (inhaleSet (ptAnyF a) w) = some ∅ at h
  have e := inhaleSet_nonempty w2 (ptAnyF a) (a := PUnit.unit) ⟨.num 0, rfl⟩
    ⟨_, Heap.join_single hn (.num 0)⟩
  exact e.ne_empty (Option.some.inj h)

end Silmaril.SSA.PendingJoins.Arguments
