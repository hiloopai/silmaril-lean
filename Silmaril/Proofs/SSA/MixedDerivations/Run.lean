module

public import Silmaril.SSA.MixedDerivations.Program.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

private abbrev S := signature ℕ Unit interp.ty
private abbrev X := interp.lab (.arr loc)
private abbrev Path := SSA.Tree (thrSig ℕ S).R X
private abbrev A := (thrSig ℕ S).Act

private noncomputable def checkEntry (d l : ℕ) : Path :=
  SSA.Tree.node (⟨.inl (.inr (.observe valTy)), liftHeap (Cells ℕ Unit) (Std.ptValF d)⟩ : A)
    fun _ => Tree.ret l

private noncomputable def path (d : ℕ) (v : Val ℕ) : Path :=
  SSA.Tree.node (⟨.inl (.inl (.inr .allocAt)), v⟩ : A) (checkEntry d)

private noncomputable def image (c : threads.Tr X) : Path :=
  Tree.forget (Tree.relabel (ghostMap interp.ty W actions) (ghostMap_retBij replies) c)

private theorem image_node (k : interp.sig.Kind) (a : interp.sig.Arg k)
    (κ : interp.sig.Ret k → threads.Tr X) :
    image ((Tree.thrF (SSA.Tree.node (⟨k, a⟩ : interp.sig.Act) Tree.ret)).bind κ) =
      SSA.Tree.node (⟨.inl ((ghostMap interp.ty W actions).kind k),
        (ghostMap interp.ty W actions).arg k a⟩ : A)
        (fun b => image (κ ((ghostMap interp.ty W actions).ret k b))) := by
  have he : (Tree.thrF (SSA.Tree.node (⟨k, a⟩ : interp.sig.Act) Tree.ret)).bind κ =
      SSA.Tree.node (⟨.inl k, a⟩ : (thrSigF ℕ threads.Fml interp.sig).Act) κ := by
    erw [Tree.thrF_node_mk, Tree.bind_node]
    congr 1
    funext b
    erw [Tree.thrF_ret, Tree.ret_bind]
  erw [image, he, Tree.relabel_act, Tree.forget_node]
  rfl

private theorem image_program (d : ℕ) (v : Val ℕ) :
    image (program.den (inputs d v)) = path d v := by
  simp only [program, CTm.den]
  erw [image_node]
  unfold path
  congr 1
  · change (⟨.inl (.inl (.inr .allocAt)), interp.val (.var .z) (inputs d v)⟩ : A) = _
    erw [Interpretation.val.eq_1]
    rfl
  · funext l
    erw [image_node, probe_family]
    unfold checkEntry
    congr 1
    funext b
    rw [image, Tree.relabel_ret, Tree.forget_ret]
    change (Tree.ret (interp.val (.var (.s .z)) (((inputs d v), l), b)) : Path) = _
    simp only [Interpretation.val.eq_1, Interpretation.var]

private theorem alloc_step (l : ℕ) (v : Val ℕ) (V : RA.View ℕ) (m : Mem ℕ)
    (hm : l ∉ supp m) (hv : l ∉ supp v) (hV : l ∉ supp V) :
    (pool ℕ Unit interp.ty).ActStep ⟨.inl (.inr .allocAt), (v, V)⟩ m {l}
      (l, V.set l 1) (wr m l 1 Nat.zero_lt_one v V) := by
  refine ⟨_, RAV.step_alloc v V m, ⟨l, 1, Nat.zero_lt_one, hm, hv, hV, rfl⟩, ?_,
    Finset.disjoint_singleton_left.mpr hm⟩
  change {l} ⊆ supp (𝔸 := ℕ) ((l, V.set l 1), wr m l 1 Nat.zero_lt_one v V)
  rw [supp_prod, supp_prod, supp_name]
  exact Finset.subset_union_left.trans Finset.subset_union_left

private theorem check_step (d : ℕ) (v : Val ℕ) (V : RA.View ℕ) (m : Mem ℕ)
    (hm : (RAV.erase m).val d = some v) :
    (pool ℕ Unit interp.ty).ActStep
      ⟨.inr (.observe valTy), (liftHeap (Cells ℕ Unit) (Std.ptValF d), V)⟩ m ∅ (v, V) m := by
  apply (ghost_step interp.ty _ _ _ state_w1).mpr
  refine ⟨rfl, rfl, rfl, read_some.mpr ⟨?_, ?_⟩⟩
  · apply (slice_functional (heap_noCell (liftHeap_only _))).mp
    erw [slice_liftHeap]
    exact Std.ptValF_functional d
  · exact ⟨((RAV.erase m).erase d, emp), (Heap.single d v, emp),
      ⟨Std.join_erase_single hm, join_emp _⟩, rfl, rfl⟩

/-- A successful physical run from the same input as `good`.
The allocation uses timestamp one. Observe does not change the
resulting view or memory. The returned name avoids any finite set. -/
theorem exits (d : ℕ) (v : Val ℕ) (avoid : Finset ℕ) :
    ∃ l : ℕ, l ∉ avoid ∧ l ≠ d ∧
      RPoolExitsV (pool ℕ Unit interp.ty)
        (start threads actions replies (program.den (inputs d v)), Views.init (view d v))
        (owned d v).1.1 {l} l ((view d v).set l 1)
        (wr (owned d v).1.1 l 1 Nat.zero_lt_one v (view d v)) := by
  let m := (owned d v).1.1
  let V := view d v
  let σ := St.init (path d v)
  obtain ⟨l, hl⟩ := Finset.exists_notMem
    (insert d (avoid ∪ supp m ∪ supp v ∪ supp V ∪ supp σ ∪ supp (Views.init V)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hl
  obtain ⟨hne, ⟨⟨⟨⟨ha, hm⟩, hv⟩, hV⟩, hs⟩, hvs⟩ := hl
  let n := wr m l 1 Nat.zero_lt_one v V
  let U := V.set l 1
  have hn : (RAV.erase n).val d = some v := by
    rw [show RAV.erase n = (Heap.single d v).set l v by
      unfold n m owned
      rw [erase_wr, erase_ofHeap], Heap.set_val, ite_eq_right (Ne.symm hne), Std.single_val_self]
  have hpath : HasSupp (path d v) := by
    rw [← image_program]
    exact ⟨_, Tree.forget_supports (Tree.relabel_supports (program.supports_den _))⟩
  have hcheck : HasSupp (checkEntry d l) := by
    obtain ⟨s, h⟩ := hpath
    exact ⟨_, Tree.supports_node_sub h l⟩
  have hret : HasSupp (Tree.ret l : Path) := by
    obtain ⟨s, h⟩ := hcheck
    exact ⟨_, Tree.supports_node_sub h v⟩
  let MR := pool ℕ Unit interp.ty
  have h₁ : RPoolStep MR (σ, Views.init V) m {l}
      (St.init (checkEntry d l), Views.init U) n :=
    RPoolStep.base (St.tree_init_main hpath) (alloc_step l v V m hm hv hV)
      (Finset.disjoint_singleton_left.mpr hs) (Finset.disjoint_singleton_left.mpr hvs)
  have h₂ : RPoolStep MR (St.init (checkEntry d l), Views.init U) n ∅
      (St.init (Tree.ret l : Path), Views.init U) n :=
    RPoolStep.base (St.tree_init_main hcheck) (check_step d v U n hn)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  obtain ⟨_, hr⟩ := hret
  have hd : (St.init (Tree.ret l : Path)).Done l :=
    ⟨Tree.fs_val hr, fun _ _ h => by cases h⟩
  refine ⟨l, ha, hne, ?_⟩
  change RPoolExitsV MR (St.init (image (program.den (inputs d v))), Views.init V) m {l} l U n
  rw [image_program]
  have hx := RPoolExitsV.step h₁ (RPoolExitsV.step h₂ (RPoolExitsV.done hd))
  simp only [Finset.union_empty] at hx
  exact hx

end Allocation

end Silmaril.Proofs.SSA.MixedDerivations
