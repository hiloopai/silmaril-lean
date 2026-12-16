module

public import Silmaril.SSA.ContextsComparison.Observed.Defs

/-! # An owned read selects the argument of a pinned hole -/

public section

namespace SSA.ContextsComparison.Observed.Proofs

open Nom Ref SepAlg SSA.Std Machine
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "T" => thr A
local notation "M" => Model.Mt (model A)

variable {a : A} {v : Val A} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}

private theorem read_support (ha : a ∈ D) : Supports (↑D : Set A) ((model A).act SEOp.read a) := by
  rw [act_read]
  apply Tree.supports_op
  exact (supp_supports _).mono (Finset.coe_subset.mpr (by simpa [supp_readA] using ha))

private theorem value_support (hp : supp p ⊆ D) (hv : p.1.val a = some v) : supp v ⊆ D := by
  rw [supp_prod] at hp
  exact (Heap.supp_val_subset hv).trans (Finset.subset_union_left.trans hp)

private theorem safe_read (ha : a ∈ D) (hp : supp p ⊆ D) (hv : p.1.val a = some v) :
    (M).SafeD (T).sem (fun _ => {(v, p)}) (fun _ => ∅) D
      (Tree.thrF ((model A).act SEOp.read a)) p := by
  have hs := Tree.thrF_supports (Fml := (thr A).Fml) (read_support ha)
  erw [act_read, Tree.op, Tree.thrF_node] at hs ⊢
  refine safeD_base hs fun g w j => ?_
  have hw := Heap.join_val j hv
  have ok := read_ne_none_of hw
  refine ⟨?_, fun B b w' ⟨O, e, mem, sb, dis⟩ hd => ?_⟩
  · exact (mt_step SEOp.read a w).trans_ne ok
  · have s : (M).Step (Tree.op (readA a)) w B (Tree.ret b) w' := step_op_iff.mpr
      ⟨O, b, e, mem, sb, hd.mono_right (by simpa [supp_readA] using ha), dis, rfl⟩
    obtain ⟨hv', _, rfl⟩ := step_read_iff.mp s
    obtain rfl := Option.some.inj (hv'.symm.trans hw)
    refine ⟨_, j, ?_⟩
    erw [Tree.thrF_ret]
    exact safeD_ret (supports_ret_of_supp
      ((value_support hp hv).trans (Finset.subset_union_left.trans Finset.subset_union_left))) rfl

/-- A real read of an owned cell is equivalent to a pure return,
even when the environment moves. -/
theorem read_eq (ha : a ∈ D) (hp : supp p ⊆ D) (hv : p.1.val a = some v) :
    Pool.Equiv M (T).sem D (Tree.thrF ((model A).act SEOp.read a)) (Tree.ret v) p := by
  rw [← Tree.thrF_ret]
  have hs := value_support hp hv
  exact Pool.Equiv.of_agreeNom Heap.w1 mt_equivariant mt_noInvent (T).sem_smul hp
    (read_support ha) (supports_ret_of_supp hs) (safeD_univ (safe_read ha hp hv))
    (by rw [Tree.thrF_ret]; exact safeD_ret (supports_ret_of_supp hs) trivial)
    (agreeNom_read hv D)

variable {G : Ctx sig} {k : sig.LTy} {γ : (model A).env G} {tag : Val A → Obs}
  {K : LTyR (thr A).parts G k} {P : CAssn (thr A) G}
  {Q : Set ((model A).lab k × Part A (Heap A) (thr A).Fml)}
  {r : RegionFill A G k} {s : Finset A}

private theorem arg_support (hg : supp γ ⊆ D) (o : Obs) : supp (𝔸 := A) (γ, o) ⊆ D := by
  simpa only [supp_prod, Obs.supp_eq, Finset.union_empty] using hg

private theorem k_support (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (hr : Pool.Fill.Supports s r) :
    FunSupports (↑(D ∪ s) : Set A) (fun v : Val A => invoke γ (tag v) r) := by
  intro π h v
  have hd := fun x hx => h x (Finset.mem_union_left s hx)
  have e := hr .unit π (fun x hx => h x (Finset.mem_union_right D hx)) (γ, tag v)
  change π • invoke γ (tag v) r = invoke (π • γ) (π • tag v) r at e
  rw [smul_eq_of_fixes_supp (fun x hx => hd x (hg hx)), ht π hd] at e
  exact e

theorem readCall_support (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (hr : Pool.Fill.Supports s r) : Supports (↑(D ∪ s) : Set A) (readCall a γ tag r) := by
  intro π h
  have hs := Tree.thrF_supports (Fml := (thr A).Fml) (read_support (Finset.mem_union_left s ha))
  erw [readCall, Tree.smul_bind, hs π h]
  congr 1
  funext x
  exact (k_support hg ht hr π h _).trans (by rw [smul_inv_smul])

/-- The read and dispatch is safe for the original, token-indexed
hole signature. -/
theorem read_holed (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (ready : Ready K P a γ tag Q D p) :
    Pool.Holed M (T).sem (regTy K P) (readCall a γ tag) (fun _ => Q) (fun _ => ∅) D p := by
  obtain ⟨hp, v, hv, pre, post⟩ := ready
  refine Pool.Holed.bind (Q₁ := fun _ => {(v, p)}) (Sp := fun _ => ∅) (sΨ := D)
    (Ψ := fun v r => invoke γ (tag v) r) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (Finset.Subset.refl _) (fun _ _ hr => k_support hg ht hr)
    (.tree (safe_read ha hp hv)) ?_
  intro D' z p' hD _ e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine .hole (join_emp _) pre (arg_support (hg.trans hD) _) (hp.trans hD) ?_
  rintro _ ⟨x, y⟩ ⟨u, j, h⟩
  have e : y = u := join_func j (join_emp u)
  subst y
  exact post h

/-- For any valid pinned filling the call agrees with dispatching
at the actual contents. No independence of the token is needed here. -/
theorem read_equiv (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
    (hp : supp p ⊆ D) (hv : p.1.val a = some v) (pre : (p, tag v) ∈ P.sat γ)
    (hr : Pool.Fill.Has M (T).sem (regTy K P) s r) (hs : s ⊆ D) :
    Pool.Equiv M (T).sem D (readCall a γ tag r) (invoke γ (tag v) r) p := by
  have rep := read_holed ha hg ht (K := K) (Q := Set.univ) ⟨hp, v, hv, pre, Set.subset_univ _⟩
  have left := rep.safe hr hs
  have right := safeD_univ (X := (model A).lab k) (hr.2 .unit (γ, tag v) D p hs (arg_support hg _) hp pre)
  let f : Val A → (thr A).Tr ((model A).lab k) := fun v => invoke γ (tag v) r
  change Pool.Equiv M (T).sem D _ (f v) p
  rw [← Tree.ret_bind v f]
  apply Pool.Equiv.bind_left Heap.w1 (Model.mt_persAct localAct Heap.w1) mt_equivariant mt_noInvent
    (T).sem_smul (k_support hg ht hr.1) (Finset.union_subset (Finset.Subset.refl _) hs)
    (read_eq ha hp hv) left
  erw [Tree.ret_bind]
  exact right

end SSA.ContextsComparison.Observed.Proofs
