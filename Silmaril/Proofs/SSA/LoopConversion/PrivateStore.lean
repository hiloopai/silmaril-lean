module

public import Silmaril.SSA.LoopConversion.Standard.Defs

/-! A typed witness that the representation change can overwrite an owned cell. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore.Proofs
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

theorem typed : CValidLabT (output (A := A)) save input := by
  have hv := CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (eff_actValid A) (fun h => h.1 rfl) (fun h => h.2 rfl) (child1_der (Ax := ax A) .tot)
  intro γ x q hq D hD hp n O ha
  have hr := hv.1 (γ, x) q hq D (by rw [SSA.Designated.Ref.supp_cons]; exact hD) hp n O ha
  exact Machine.SafeDTotRev.conseq hr (fun _ _ _ h => ⟨trivial, h.2⟩) (fun _ _ => subset_rfl)

omit [Infinite A] in
private theorem project_op {F : Type} [Nominal A F] {S : ActSig}
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] (a : S.Act) :
    Tree.exits (Tree.bind (Tree.thrF (Tree.op a)) (fun _ => Tree.ret ()) :
      Tree (thrSigF A F S).R Unit) = Tree.node a (fun _ => Tree.ret ()) := by
  obtain ⟨k, v⟩ := a
  rw [Tree.op, Tree.thrF_node_mk, Tree.bind_node]
  refine (Tree.exits_node (S := S) k v _).trans ?_
  simp only [Tree.thrF_ret, Tree.ret_bind, Tree.exits_ret]

private theorem base_eq (γ : (model A).env []) (l : A) :
    Labels.base save γ l = Store.write l (.num 1) () := by
  unfold Labels.base save child1
  simp only [Ref.CTm.den]
  lg_simp
  rw [val_pair, val_var_z, val_numT]
  change Tree.exits (Tree.bind (Tree.thrF (Tree.op (writeA l (.num 1))))
    (fun _ => Tree.ret ()) : (thr A).Tr Unit) = _
  exact project_op _

theorem changes (l : A) :
    (model A).Mt.Exits (Labels.base save () l) (Heap.single l (.num 0)) ∅ () (Heap.single l (.num 1)) := by
  rw [base_eq, Store.write_exit (by simp)]
  simp [set_single]

theorem priv : Labels.Private (save (A := A)) := by
  refine ⟨trivial, fun γ x => ?_⟩
  rw [base_eq]
  exact Machine.Acts.node_intro (Store.write_stable _ _) (fun _ => Machine.Acts.ret _ _)

theorem admits (l : A) : ((Heap.single l (.num 0), emp), Obs.obs 0 ∅) ∈ (input (A := A)).at () l := by
  unfold input
  rw [cellF_assn]
  exact ⟨(emp, Obs.obs 0 ∅), ((Heap.single l (.num 0), emp), emp), ⟨rfl, rfl⟩,
    ⟨by rw [mem_pt, val_numT, val_var_z], rfl, rfl⟩, join_comm (join_emp _), join_emp _⟩

theorem empty : UniformDer.AdmitsEmpty (input (A := A)) := by
  rintro ⟨⟩ x q hq
  unfold input at hq
  rw [cellF_assn] at hq
  obtain ⟨a, b, ha, hb, j⟩ := hq
  have eq : q.1.1 = Heap.single x (.num 0) := by
    have ja : Join a.1 b.1 q.1 := j.1
    rw [ha.1] at ja
    have h := hb.1
    rw [mem_pt, val_numT, val_var_z] at h
    rw [join_func ja (join_comm (join_emp _))]
    exact h
  rw [eq]
  exact ⟨_, admits x⟩

theorem spin :
    CEqLab (PoolOrders.SC.EqSem.pool (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
      output (.fix .stoup (.snd .stoup)) (save.ssubst (.fix .stoup (.snd .stoup))) input :=
  Labels.immediate equivariantD16 noInventD16 Heap.w1 localActD16 (Store.bridge.i0)
    (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output) typed priv empty

end
end SSA.Designated.SC.Std.PrivateStore.Proofs
