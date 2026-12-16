module

public import Silmaril.SSA.FixIgnores.HeapExample.Defs
import Silmaril.SSA.FixIgnores.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Concrete runs of a precise refill in Neel Krishnaswami’s standard heap model. -/

public section

namespace Silmaril.SSA.FixIgnores.HeapExample.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem precise : Precise (owns (𝔸 := 𝔸)) :=
  fun γ => ptAnyF_determinate (addr γ.1)

private theorem dispatch_typed : TypLab (.prod invariant invariant) (dispatch (𝔸 := 𝔸)) invariant := by
  intro γ x
  cases x <;> simp only [dispatch, RTm.den, Model.val, Model.var]
  all_goals
    refine Machine.Triple.ret ((LTyR.prod invariant invariant).supports_post γ) ?_
    exact fun _ h => h

theorem typed : TypLab (.prod invariant invariant) (body (𝔸 := 𝔸)) invariant :=
  (valid_hv equivariant noInvent Heap.w1 w2 precise (validLab_none_iff.mpr dispatch_typed)).typ

theorem premise : AgreeLab (onBack owns body) (hv owns (onBack owns body)) (invariant (𝔸 := 𝔸)) :=
  premise_hv equivariant noInvent Heap.w1 w2 precise dispatch_typed

theorem equation :
    EqLab (invariant (𝔸 := 𝔸)) (.fix .stoup body) (hv owns (.fix .stoup body)) invariant :=
  fix_ignores equivariant noInvent Heap.w1 w2 precise (ValidLab.stoup .part invariant).typ typed premise

private theorem known (l : 𝔸) (n : ℕ) :
    supp (𝔸 := 𝔸) (PUnit.unit, cell l n) \ supp (ptAnyF l) = ∅ := by
  rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_punit, Finset.empty_union]
  apply supp_subset
  intro π hπ
  have mem : cell l n ∈ (ptAnyF l).sat PUnit.unit := ⟨_, rfl⟩
  obtain ⟨v, e⟩ := Fam.smul_mem hπ mem
  have eq : π l = l := by
    have d := congrArg Heap.dom e
    simpa [cell, Heap.smul_single] using d
  simp [cell, Heap.smul_single, eq]

theorem start (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k : ℕ) :
    cell (addr γ) k ∈ invariant.at γ x :=
  ⟨emp, _, rfl, ⟨_, rfl⟩, join_comm (join_emp _)⟩

private theorem refill (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k n : ℕ) :
    (model 𝔸).M.Exits ((model 𝔸).havocT ((owns.wk (A := .unit)).fam (γ, x)))
      (cell (addr γ) k) ∅ .unit (cell (addr γ) n) := by
  let F := ptAnyF (addr γ)
  have ex : (model 𝔸).M.Exits ((model 𝔸).exhale .unit F) (cell (addr γ) k) ∅ .unit emp := by
    refine Machine.exits_op_iff.mpr ⟨{Res.mk ∅ (PUnit.unit, emp)}, ?_, rfl, by simp⟩
    change orFault (exhaleSet (A := (model 𝔸).ty .unit) F _) = _
    rw [exhaleSet_eq (ptAnyF_determinate _) (join_comm (join_emp _)) (e := PUnit.unit)
      ⟨_, rfl⟩ Heap.w1, orFault_singleton]
    rfl
  have ih : (model 𝔸).M.Exits ((model 𝔸).inhale .unit F) emp ∅ .unit (cell (addr γ) n) := by
    refine Machine.exits_op_iff.mpr ⟨_, rfl, ?_, by simp⟩
    change Res.mk ∅ (PUnit.unit, cell (addr γ) n) ∈ inhaleSet (ptAnyF (addr γ)) emp
    refine ⟨PUnit.unit, _, _, ⟨_, rfl⟩, join_comm (join_emp (cell (addr γ) n)), ?_, ?_⟩
    · rw [known]
      exact Finset.disjoint_empty_left _
    · rw [known]
  have hs := supports_inhale (owns.wk (A := .unit)) (γ, x)
  unfold Model.havocT
  rw [← Finset.union_empty (∅ : Finset 𝔸)]
  exact Machine.Exits.bind (sd := supp (γ, x)) (fun π hπ _ => hs π hπ) ex
    (Finset.disjoint_empty_left _) ih

theorem round (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k n : ℕ) :
    (model 𝔸).M.Exits (body.den γ x) (cell (addr γ) k) ∅ (route x) (cell (addr γ) n) := by
  have e : dispatch.den γ x = Tree.ret (route x) := by
    cases x <;> simp only [dispatch, RTm.den, Model.val, Model.var, route]
  unfold body hv
  change (model 𝔸).M.Exits ((RTm.havoc owns (.app dispatch.wk (.var .z))).den (γ, x)) _ _ _ _
  rw [RTm.den_havoc, ← Finset.union_empty (∅ : Finset 𝔸)]
  have hs := (RTm.app (dispatch (𝔸 := 𝔸)).wk (.var .z)).supports_den (γ, x)
  refine Machine.Exits.bind (sd := supp (γ, x)) (fun π hπ _ => hs π hπ) (refill γ x k n)
    (Finset.disjoint_empty_left _) ?_
  have he : (RTm.app dispatch.wk (.var .z)).den (γ, x) = dispatch.den γ x :=
    congrFun (RTm.den_lam_eta dispatch γ) x
  rw [he, e]
  exact .ret _ _

theorem nondeterministic (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k : ℕ) :
    ¬ (model 𝔸).M.OneOut (body.den γ x) (cell (addr γ) k) := by
  have ex (n : ℕ) : (model 𝔸).M.ExitsTo (body.den γ x) (cell (addr γ) k)
      (Res.mk ∅ (route x, cell (addr γ) n)) := ⟨_, _, _, round γ x k n, rfl⟩
  rintro ⟨_, ⟨_, no⟩ | ⟨_, _, _, uniq⟩⟩
  · exact no _ (ex 0)
  have eq := (uniq _ (ex 0)).trans (uniq _ (ex 1)).symm
  have h := congrArg (fun p => p.2.val (addr γ)) (Res.eq_of_mk_eq_mk_empty eq).1
  simp [cell, Heap.single_val] at h

theorem no_det {m : Mode} {φ : Fx}
    (ht : ValidLab m ((LTyR.prod invariant invariant).set Fx.one)
      (body (𝔸 := 𝔸)) (invariant.set φ)) : ¬ φ.det := by
  intro det
  let γ : (model 𝔸).env ctx := (.unit, Classical.arbitrary 𝔸)
  let x : (model 𝔸).ty flag := .inr .unit
  exact nondeterministic γ x 0 ((validLab_one_iff.mp ht γ x).2.2.1 det _ (start γ x 0) _ _ (join_emp _))

theorem two_rounds (γ : (model 𝔸).env ctx) (k n : ℕ) :
    (model 𝔸).M.ExitsTo ((RTm.fix .stoup body).den γ (.inr .unit)) (cell (addr γ) k)
      (Res.mk ∅ ((.inl .unit : (model 𝔸).ty flag), cell (addr γ) n)) := by
  let x : (model 𝔸).ty flag := .inr .unit
  let y : (model 𝔸).ty flag := .inl .unit
  have h : (model 𝔸).M.RExits (body.den γ) (supp γ) (body.den γ x)
      (cell (addr γ) k) ∅ y (cell (addr γ) n) := by
    rw [← Finset.union_empty (∅ : Finset 𝔸)]
    exact .next (round γ x k 0) (Finset.disjoint_empty_left _)
      (.done (round γ y 0 n) (Finset.disjoint_empty_left _))
  obtain ⟨B, z, w, run, eq⟩ := h.exits (body.funSupports_den γ) Finset.Subset.rfl
  change (model 𝔸).M.ExitsTo (Tree.bind (Tree.dagger (body.den γ) x) Tree.ret) _ _
  rw [Tree.bind_ret, Tree.dagger_fix]
  exact ⟨B, z, w, run, eq⟩

end Silmaril.SSA.FixIgnores.HeapExample.Proofs
