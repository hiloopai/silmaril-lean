module

public import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Defs

/-! The second component is genuinely unrestricted. The substituted
body, including the exhale assertion, depends on the first alone. -/

public section
namespace SSA.BasePreservation.PointerFlow.Example.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem first_at (γ : (model N).env Γ) (a : (model N).ty Pair) :
    (model N).val (first Γ) (γ, a) = a.1 := by
  simp only [first, Model.val, Model.var]

private theorem projected (γ : (model N).env Γ) (a : (model N).ty Pair) :
    (model N).substEnv (project Γ) (γ, a) = (γ, a.1) := by
  rw [project, Model.substEnv_cons, Model.substEnv_ofRen, Model.renEnv_wk, first_at]

theorem offered (δ : (model N).env (Addr :: Γ)) (a : (model N).ty Pair) (w : Heap N) :
    w ∈ (offer N Γ).sat (δ, a) ↔ a.1 = δ.2 ∧ w = emp := by
  change w ∈ (returnedName N Γ).sat ((model N).substEnv (project _) (δ, a)) ↔ _
  rw [projected]
  change (a.1 = (model N).val (.var .z) δ ∧ w = emp) ↔ _
  rw [Model.val_var]
  rfl

theorem acquires : Acquires (offer N Γ) (project (Addr :: Γ)) := by
  intro δ a w hw
  obtain ⟨e, rfl⟩ := (offered δ a w).mp hw
  constructor
  · rw [projected, supp_cons, e]
    obtain ⟨γ, x⟩ := δ
    erw [supp_cons (I := model N) (Γ := Γ) (A := Addr) γ x]
    exact Finset.union_subset Finset.Subset.rfl Finset.subset_union_right
  · intro _ _ k
    cases k

theorem checked : Checked (program N Γ) := by
  let r : RTm (model N) (Addr :: Addr :: Γ) (.arr Addr) .reg :=
    .exhale .unit (returnedName N Γ).wk (.app .stoup (.var (.s .z)))
  have h : Checked r := .exhale _ (.app _ .stoup)
  have a := Checked.acquire (project (Addr :: Γ)) acquires h
  have eq : r.subst (project (Addr :: Γ)) =
      .exhale .unit (offer N Γ).wk (.app .stoup (first (Addr :: Γ)).wk) := by
    simp only [r, RTm.subst, csubst, Tm.subst, Tm.up_pure, Subst.lift, offer, project, Subst.cons]
  rw [eq] at a
  exact .slet (.lam a) (.new (.app _ .stoup))

theorem outside : ¬ Footprints.Known (offer N []) := by
  intro h
  let x := Classical.choice (inferInstance : Nonempty N)
  let δ : (model N).env [Addr] := ((), x)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  apply hy ((h δ (x, y) emp ((offered δ (x, y) emp).mpr ⟨rfl, rfl⟩)).1 ?_)
  change y ∈ supp (𝔸 := N) (x, y)
  rw [supp_prod, supp_name y]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

end SSA.BasePreservation.PointerFlow.Example.Proofs
