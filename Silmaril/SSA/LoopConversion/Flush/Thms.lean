module

public import Silmaril.SSA.LoopConversion.Flush.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms
public import Silmaril.SSA.LoopConversion.Backup.Obstruction
public import Silmaril.SSA.LoopConversion.Alternatives.Thms

import Silmaril.Proofs.SSA.LoopConversion.Flush

/-! Directional loop simulation for a standard store with a parameter-dependent address and value. -/

public section
namespace SSA.Designated.SC.Std.Flush
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty}
  (l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)) (v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val))

variable {M N : LTyR (thr A).parts Γ (.arr U)}

/-- The designated label projects to a single standard heap write. -/
theorem base (γ : (model A).env Γ) (x : (model A).ty U) :
    Labels.base (flush l v) γ x = Store.write (address l γ x) (value v γ x) x :=
  Proofs.base l v γ x

/-- The full threaded denotation has no fork, lock or join. -/
theorem den (γ : (model A).env Γ) (x : (model A).ty U) :
    (flush l v).den γ x = Tree.thrF (Store.write (address l γ x) (value v γ x) x) :=
  Proofs.den l v γ x

/-- Every compatible frame remains compatible, and no new frame fits. -/
theorem private_flush : Labels.Private (flush (A := A) l v) := by
  refine ⟨trivial, fun γ x => ?_⟩
  rw [base]
  exact Machine.Acts.node_intro (Store.write_stable _ _) (fun _ => Machine.Acts.ret _ _)

/-- Total label validity follows from the point update on the owned part. -/
theorem total (upd : Updates l v M N) : CValidLabT N (flush l v) M :=
  Proofs.total l v upd

/-- The single outcome includes the final owned heap. -/
theorem single (upd : Updates l v M N) : Labels.Single M (flush l v) := by
  rintro γ x w ⟨τ, o, h⟩
  rw [base]
  exact Store.write_one (upd γ x ((w, τ), o) h).1

theorem save_valid (upd : Updates l v M N) : CValidLab (snapshot l v M) (save l v) M :=
  Proofs.save_valid l v upd

theorem restore_valid : CValidLab M (restore l) (snapshot l v M) :=
  Proofs.restore_valid l v

/-- Reading and restoring the old value after a store leaves the entry unchanged. -/
theorem trip (upd : Updates l v M N) :
    CEqLab (PoolOrders.SC.Std.poolEq A) M ((save l v).ssubst (restore l)) .stoup M :=
  Proofs.trip l v upd

/-- On the auxiliary type, restoring then flushing just drops the saved value. -/
theorem project (upd : Updates l v M N) :
    CEqLab (PoolOrders.SC.Std.poolEq A) N ((restore l).ssubst (flush l v)) drop (snapshot l v M) :=
  Proofs.project l v upd

theorem drop_pure : (drop (A := A) (ξ := ξ) (U := U)).Pure := .lam (.letpair _ (.app _ .stoup))

/-- The retention test is exactly the name guard on the pure projection. -/
theorem retains_iff : Retains l v M ↔ (drop (ξ := ξ)).KeepsNames (snapshot l v M) :=
  Proofs.retains_iff l v

/-- A store can participate in a choice of conversions with the same endpoints. -/
theorem forwardBackup (upd : Updates l v M N) :
    Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M N (flush l v) :=
  Labels.ForwardBackup.of_equations (total l v upd).forget (save_valid l v upd) (restore_valid l v)
    (trip l v upd) (project l v upd) drop_pure

variable {k z : sigD16.LTy} {K : LTyR (thr A).parts Γ k} {L : LTyR (thr A).parts Γ z}
  {e : CTm (thr A) Γ ξ z (.lab k)} {t u : CTm (thr A) Γ ξ (.prod k (.arr U)) (.lab (.arr U))}
  (upd : Updates l v M N) (ve : CValidLab L e K)
  (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K N) u N)
include upd ve vt vu

/-- The converted loop adds no observations, even if the overwritten
value carried a name that the updated heap no longer mentions. -/
theorem forward (sq : Labels.Ordered M ((flush l v).ssubst u) (t.ssubst (Labels.edge (flush l v)))) :
    Labels.Ordered M ((flush l v).ssubst (.fix e u)) (.fix e t) :=
  (forwardBackup l v upd).forward ve vt vu sq

/-- The opposite one-way premise suffices with name retention. -/
theorem backward (keep : Retains l v M)
    (sq : Labels.Ordered M (t.ssubst (Labels.edge (flush l v))) ((flush l v).ssubst u)) :
    Labels.Ordered M (.fix e t) ((flush l v).ssubst (.fix e u)) :=
  Labels.backup_backward_of_le equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu
    (total l v upd).forget (save_valid l v upd) (restore_valid l v) (trip l v upd) (project l v upd)
    drop_pure sq ((retains_iff l v).mp keep)

/-- With the full square and retention, loop equality for arbitrary
partially valid bodies and a common exit on the standard heap. -/
theorem simulation (keep : Retains l v M)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M N t u (flush l v)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((flush l v).ssubst (.fix e u)) M :=
  Labels.with_backup equivariantD16 Heap.w1
    (PoolOrders.SC.EqSem.pool_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
    ve vt vu (total l v upd).forget (save_valid l v upd) (restore_valid l v)
    (trip l v upd) (project l v upd) drop_pure ((retains_iff l v).mp keep) sq

end
end SSA.Designated.SC.Std.Flush
