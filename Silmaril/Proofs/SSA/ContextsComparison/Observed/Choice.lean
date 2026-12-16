module

public import Silmaril.Proofs.SSA.ContextsComparison.Observed.Dispatch

/-! # A safe representative of the context that hides a heap choice -/

public section

namespace SSA.ContextsComparison.Observed.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

noncomputable section

local instance : SepAlg (Tok ℤ T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ T.Fml)).toSepAlg
local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg
local instance : SepAlg (LPart ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (LPart ℤ (Heap ℤ) T.Fml)).toSepAlg

variable {γ : (model ℤ).env Γ} {D : Finset ℤ}

private theorem tag_supported : FunSupports (↑D : Set ℤ) obligation := by
  intro π _ v
  rw [Obs.smul_eq]
  cases v <;> rfl

private theorem loc_known (hd : supp γ ⊆ D) : γ.2 ∈ D := by
  erw [supp_prod, supp_name] at hd
  exact hd (Finset.mem_union_right _ (Finset.mem_singleton_self _))

private theorem env_known (hd : supp γ ⊆ D) : supp (𝔸 := ℤ) (γ, ()) ⊆ D := by
  erw [supp_prod, supp_punit, Finset.union_empty]
  exact hd

private abbrev result := (liftA T ((cell 0).or (cell 1))).star initial.wk
private abbrev delivered : LTyR T.parts Γ (.arr .unit) := .arr .unit result Fx.one

private theorem value {n : ℕ} {w : Heap ℤ} (h : w ∈ (cell n).sat (γ, ())) :
    w.val γ.2 = some (.num n) := by
  rw [cell, mem_pt, val_var_s, Std.val_var_z, val_numT] at h
  exact h.symm ▸ single_val_self _ _

private theorem ready {p : Part ℤ (Heap ℤ) T.Fml} (hp : supp p ⊆ D)
    (hm : ((), p) ∈ postD delivered γ (Obs.obs ⊤ ∅)) :
    Ready (L Δ) pre γ.2 (γ, ()) obligation (postD (L Γ) γ (Obs.obs ⊤ ∅)) D p := by
  obtain ⟨O, x, y, ⟨h, ht, ho⟩, hinit, hj⟩ := hm
  have ep : p = x.1 := join_func hj.1 (hinit.1.symm ▸ join_emp _)
  have eo : (Obs.obs ⊤ ∅).set O = Obs.obs ⊤ ∅ :=
    (join_func hj.2 (ho.symm ▸ Obs.join_none_left _)).trans hinit.2
  cases h with
  | inl h =>
    refine ⟨hp, .num 0, ep.symm ▸ value h, .inl ?_, fun _ _ => ⟨∅, trivial⟩⟩
    rw [ep]
    exact ⟨h, ht, rfl⟩
  | inr h =>
    refine ⟨hp, .num 1, ep.symm ▸ value h, .inr ?_, fun _ _ => ⟨∅, trivial⟩⟩
    refine ⟨x, y, ⟨h, ht, ho⟩, hinit, ?_⟩
    change Join x y (p, Obs.obs ⊤ ∅)
    exact eo ▸ hj

private theorem choose_ready (hd : supp γ ⊆ D) :
    (model ℤ).Mt.SafeD T.sem
      (fun E => {z | Ready (L Δ) pre γ.2 (γ, ()) obligation (postD (L Γ) γ (Obs.obs ⊤ ∅)) E z.2})
      (fun _ => ∅) D (choose γ) emp := by
  let r := CTm.inhale .unit ((cell 0).or (cell 1)) (CTm.retVar T Γ .unit)
  have valid : CValidReg delivered r initial :=
    CValidReg.inhale equivariant Heap.w1 (CValidReg.retVar _ _)
  have den : r.den γ = choose γ := by
    change Tree.bind (choose γ) (fun a => (CTm.retVar T Γ .unit).den (γ, a)) = _
    simp only [CTm.den_retVar, Tree.bind_ret]
  have he : supp (emp : Part ℤ (Heap ℤ) T.Fml) ⊆ D := by rw [supp_emp]; exact Finset.empty_subset _
  have hs := SafeAt.names equivariant Heap.w1
    (valid γ (emp, Obs.obs ⊤ ∅) ⟨rfl, rfl⟩ D hd he) hd he
  rw [den] at hs
  exact hs.conseq (fun _ _ h => ready h.2 h.1) (fun _ => subset_rfl)

theorem representative_equiv (hd : supp γ ⊆ D) (r : ContextHoles.Filling T Δ (.arr .unit))
    (hr : Pool.Fill.Has (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ r.toFill) :
    Pool.Equiv (model ℤ).Mt T.sem D (representative γ r.toFill) (ContextHoles.eval r.run context γ) emp :=
  dispatch_equiv (loc_known hd) (env_known hd) tag_supported (choose_ready hd) r hr

theorem represents (hd : supp γ ⊆ D) :
    Represents (L Δ) pre context (L Γ) γ (Obs.obs ⊤ ∅) D emp (representative γ) := by
  refine ⟨dispatch_holed (loc_known hd) (env_known hd) tag_supported (choose_ready hd), ?_⟩
  intro r hr g w hg hj
  have he : supp (emp : Heap ℤ) ⊆ D := by rw [supp_emp]; exact Finset.empty_subset _
  exact (Pool.Equiv.out_closed mt_equivariant mt_noInvent Heap.w1
    (representative_equiv hd r hr) he hg hj).1

theorem representative_out (γ : (model ℤ).env Γ) (r : CTm T Δ (.arr .unit) .reg)
    (hr : CValidReg (L Δ) r pre) (w : Heap ℤ) :
    (model ℤ).Mt.withSched.out (run (St.init (Tree.forget (representative γ (regFill r))))) w =
        (model ℤ).Mt.withSched.out (run (St.init (Tree.forget ((context.plug r).den γ)))) w ∧
      ¬ (model ℤ).Mt.withSched.Faults (run (St.init (Tree.forget (representative γ (regFill r))))) w ∧
      ¬ (model ℤ).Mt.withSched.Faults (run (St.init (Tree.forget ((context.plug r).den γ)))) w := by
  let D := supp (𝔸 := ℤ) γ ∪ supp w
  have he : supp (emp : Heap ℤ) ⊆ D := by rw [supp_emp]; exact Finset.empty_subset _
  have hw : supp w ⊆ D := Finset.subset_union_right
  have eq := representative_equiv (D := D) (γ := γ) Finset.subset_union_left (.ofTerm r) hr.has
  erw [ContextHoles.eval_plug] at eq
  have hj := join_comm (join_emp w)
  have out := Pool.Equiv.out_closed mt_equivariant mt_noInvent Heap.w1 eq he hw hj
  have rev := Pool.Equiv.out_closed mt_equivariant mt_noInvent Heap.w1 eq.symm he hw hj
  exact ⟨out.1, out.2, rev.2⟩

end

end SSA.ContextsComparison.Observed.Proofs
