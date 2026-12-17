module

public import Silmaril.SSA.LoopConversion.Standard.Thms
public import Silmaril.SSA.LoopConversion.Backup.Thms
public import Silmaril.SSA.LoopConversion.Flush.Thms
import Silmaril.Proofs.SSA.LoopConversion.Projected.Projection

/-! Neel Krishnaswami's `child1` drops its input parameter while retaining the owned location. -/

public section

namespace SSA.Designated.SC.Std.Flush
open _root_.SSA.Std _root_.SSA.Designated.Ref LoopConversion
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty} {k p z : sigD16.LTy}
  {l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)} {v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val)}
  {M N : LTyR (thr A).parts Γ (.arr U)} {V : LTyR (thr A).parts Γ p}
  {K : LTyR (thr A).parts Γ k} {L : LTyR (thr A).parts Γ z}
  {e : CTm (thr A) Γ ξ z (.lab k)} {t : CTm (thr A) Γ ξ (.prod k (.arr U)) (.lab (.arr U))}
  {u : CTm (thr A) Γ ξ (.prod k p) (.lab p)} {f h : CTm (thr A) Γ ξ p (.lab (.arr U))}

/-- A store may also change the parameter type. The stored value and address
may depend on the environment and input. Check the two name guards in order. -/
theorem ProjectedProofs.simulation (upd : Updates l v M N) (old : Retains l v M)
    (pure : f.Pure) (vf : CValidLab V f N) (param : f.KeepsNames N)
    (post : CEqLab (PoolOrders.SC.Std.poolEq A) V h (.slet f (flush l v)) M)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K V) u V)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M V t u h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) M := by
  have vr := restore_valid (M := M) l v
  have proj := project l v upd
  exact Labels.with_backup equivariantD16 Heap.w1
    (PoolOrders.SC.EqSem.pool_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
    ve vt vu post.left (save_valid l v upd) vr (trip l v upd)
    (Projected.Proofs.project equivariantD16 Heap.w1 vr vf post proj) (.slet pure drop_pure)
    (Projected.Proofs.names drop_pure proj.right ((retains_iff l v).mp old) param) sq

end SSA.Designated.SC.Std.Flush

namespace SSA.Designated.SC.Std.PrivateStore.SaveProofs
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {M : LTyR (thr A).parts [] loc}

-- Separation frames the points-to assertion, so the child owns the old number.
theorem input_zero (γ : (model A).env []) (x : A) (q : LPart A (Heap A) (thr A).Fml)
    (hq : q ∈ input.at γ x) : q.1.1.val x = some (.num 0) := by
  unfold input at hq
  rw [cellF_assn] at hq
  obtain ⟨a, b, _, hb, j⟩ := hq
  have h := hb.1
  rw [mem_pt, val_numT, val_var_z] at h
  apply Heap.join_val (join_comm j.1.1)
  rw [h]
  simp [Heap.single, Heap.set_val]

theorem input_owned : HasCell (input (A := A)) :=
  fun γ x q h => Heap.mem_dom_of_eq_some (input_zero γ x q h)

theorem input_retained (j : ℕ) : Retained (input (A := A)) j := by
  intro γ x q h v hv
  rw [Option.some.inj (hv.symm.trans (input_zero γ x q h)), Val.supp_num]
  exact Finset.empty_subset _

private def erase : Label (A := A) done loc := .lam (.app .stoup .unit)

private theorem erase_valid : CValidLabT (output (A := A)) erase (holds 1) := by
  intro γ l q hq D hd hp m O ha
  exact Machine.safeDTot_retRev (fun π _ => Tree.smul_ret π ()) ⟨trivial, fun _ => rfl⟩

private theorem erase_names : (erase (A := A)).KeepsNames (holds 1) := by
  apply Ref.CTm.keepsNames_of_part
  intro γ x q hq
  rw [supp_name, Finset.singleton_subset_iff, supp_prod]
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hq)))

private theorem save_eq (γ : (model A).env []) :
    (save (A := A)).den γ = (Ref.CTm.slet erase (put 1)).den γ := by
  funext x
  unfold save child1 put erase
  simp only [Ref.CTm.den]
  rw [Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.ret_bind]

theorem save_owned (hm : HasCell M) : CValidLabT output save M := by
  have v := SafeRel.ValidLab.slet (R := scTot (thr A)) (scTot_seq equivariantD16 Heap.w1)
    erase_valid (put_owned 1 hm)
  intro γ x q hq D hd hp m O ha
  rw [save_eq]
  exact v γ x q hq D hd hp m O ha

theorem save_base (γ : (model A).env []) (l : A) :
    Labels.base save γ l = Store.write l (.num 1) () := by
  unfold Labels.base
  rw [save_eq]
  change Tree.exits (Tree.bind ((put 1).den γ l) (erase.den γ)) = _
  rw [put_den, Store.write, writeA, Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, .num 1),
    Tree.bind_node]
  erw [Tree.exits_node (S := (model A).sig) (.inl SEOpD16.write) (l, .num 1)]
  congr 1
  funext y
  erw [Tree.thrF_ret, Tree.ret_bind]
  exact Tree.exits_ret _

private theorem restore_save (hm : HasCell M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (restore.ssubst save)
      (.slet erase dropValue) (snapshot M 1) :=
  Projected.Proofs.project equivariantD16 Heap.w1 (restore_snapshot 1) erase_valid.forget
    (CEqLab.of_eq equivariantD16 Heap.w1 (save_owned hm).forget save_eq) (snapshot_project 1 hm)

private theorem pure : (Ref.CTm.slet (erase (A := A)) dropValue).Pure :=
  .slet (.lam (.app _ .stoup)) drop_pure

private theorem keeps (hm : HasCell M) (keep : Retained M 1) :
    (Ref.CTm.slet (erase (A := A)) dropValue).KeepsNames (snapshot M 1) :=
  Projected.Proofs.names drop_pure (snapshot_project 1 hm).right ((retained_iff 1).mp keep) erase_names

theorem save_backup (hm : HasCell M) :
    Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M output save :=
  Labels.ForwardBackup.of_equations (save_owned hm).forget (stash_snapshot 1 hm) (restore_snapshot 1)
    (snapshot_trip 1 hm) (restore_save hm) pure

variable {l k : sigD16.LTy} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
  {e : Label (A := A) l k} {t : Label (A := A) (.prod k loc) loc} {u : Label (A := A) (.prod k done) done}

theorem save_backward (hm : HasCell M) (keep : Retained M 1)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K output) u output)
    (cmp : Labels.Ordered M (t.ssubst (Labels.edge save)) (save.ssubst u)) :
    Labels.Ordered M (.fix e t) (save.ssubst (.fix e u)) :=
  Labels.backup_backward_of_le equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu
    (save_owned hm).forget (stash_snapshot 1 hm) (restore_snapshot 1)
    (snapshot_trip 1 hm) (restore_save hm) pure cmp (keeps hm keep)

theorem save_equation (hm : HasCell M) (keep : Retained M 1)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K output) u output)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M output t u save) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (save.ssubst (.fix e u)) M :=
  Labels.with_backup equivariantD16 Heap.w1
    (PoolOrders.SC.EqSem.pool_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
    ve vt vu (save_owned hm).forget (stash_snapshot 1 hm) (restore_snapshot 1)
    (snapshot_trip 1 hm) (restore_save hm) pure (keeps hm keep) sq

end
end SSA.Designated.SC.Std.PrivateStore.SaveProofs
