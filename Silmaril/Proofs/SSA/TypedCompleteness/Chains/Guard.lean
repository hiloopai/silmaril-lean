module

public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Pass
public import Silmaril.SSA.AllocationFreshness.Support.Thms
public import Silmaril.SSA.BaseStructure.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {r : RTm (model N) Γ l .reg}
  {t : RTm (model N) (.base .loc :: Γ) l .reg}

theorem ren_comp {Θ : Ctx sig} (r : RTm (model N) Γ l .reg) (ρ : Ren Γ Δ) (σ : Ren Δ Θ) :
    (r.ren ρ).ren σ = r.ren (ρ.comp σ) := by
  rw [← BaseStructure.subst_ofRen, ← BaseStructure.subst_ofRen, BaseStructure.subst_subst,
    ← BaseStructure.subst_ofRen]
  congr 1
  funext B x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Ren.comp, Tm.up]

theorem chain_id (hc : Chain r) : r.ren (Ren.id Γ) = r := by
  induction hc with
  | ret v => simp only [RTm.ren, Tm.ren_id]
  | alloc v _ ih => simp only [RTm.ren, Tm.ren_id, Ren.lift_id, ih]

/-- Remainders on which a specific allocation candidate works. -/
@[expose] noncomputable def candidate (v : Tm sig .pure Γ (.base .val))
    (ht : Chain t) (k : ℕ) (L : LTyR (model N) Γ l) : Assn (model N) (.base .loc :: Γ) where
  sat δ := {w | ∀ u, Join (Heap.single (𝔸 := N) δ.2 ((model N).val v δ.1)) w u → Pass k t δ u (L.at δ.1)}
  smul_mem π δ w h u hj := by
    change Join (Heap.single (π δ.2) ((model N).val v (π • δ.1))) (π • w) u at hj
    rw [(model N).val_smul, ← Heap.smul_single] at hj
    have hj' := NomSepAlg.join_smul π⁻¹ hj
    simp only [inv_smul_smul] at hj'
    have hh := pass_perm ht π (h _ hj') (LTyR.at_smul_mem π L δ.1)
    rwa [smul_inv_smul] at hh

/-- Record the adaptive exceptions by a ghost whose support contains them. -/
@[expose] noncomputable def guardNames (B : sig.Ty)
    (Q : Assn (model N) (.base .loc :: Γ)) : Assn (model N) (B :: Γ) where
  sat δ := {w | ∀ x : N, x ∉ supp δ.2 → w ∈ Q.sat (δ.1, x)}
  smul_mem π δ w h x hx := by
    change x ∉ supp (π • δ.2) at hx
    rw [supp_smul, FinPerm.mem_map] at hx
    have hh := Q.smul_mem π _ _ (h (π⁻¹ x) hx)
    change π • w ∈ Q.sat (π • δ.1, π (π⁻¹ x)) at hh
    simpa using hh

theorem covered {k : ℕ} {P : Assn (model N) Γ} (Q : Assn (model N) (.base .loc :: Γ))
    (h : ∀ γ w, w ∈ P.sat γ → Except k fun x : N => w ∈ Q.sat (γ, x)) :
    ∃ B : sig.Ty, P.Entails (guardNames B Q).ex := by
  obtain ⟨B, hb⟩ := AllocationFreshness.covering_type (N := N) k
  refine ⟨B, fun γ w hw => ?_⟩
  obtain ⟨D, hd, he⟩ := h γ w hw
  obtain ⟨b, hb⟩ := hb D hd
  exact ⟨b, fun x hx => he x (fun hh => hx (hb hh))⟩

theorem guard_at {B : sig.Ty} {Q : Assn (model N) (.base .loc :: Γ)}
    {γ : (model N).env Γ} {b : (model N).ty B} {x : N} {w : Heap N}
    (h : w ∈ (guardNames B Q).sat (γ, b))
    (hf : Disjoint (supp (𝔸 := N) x) (supp ((γ, b) : (model N).env (B :: Γ)))) :
    w ∈ Q.sat (γ, x) := by
  rw [supp_name, supp_cons, Finset.disjoint_singleton_left, Finset.mem_union, not_or] at hf
  exact h x hf.2

/-- The residual precondition of the original fresh action rule. -/
@[expose] noncomputable def added (v : Tm sig .pure Γ (.base .val)) (P : Assn (model N) Γ) :
    Assn (model N) (.base .loc :: Γ) :=
  (((allocSpec.postAt v .unit).star P.wk).and Assn.fresh)

theorem guard_pass {B : sig.Ty} {k : ℕ} {L : LTyR (model N) Γ l}
    {v : Tm sig .pure Γ (.base .val)} (hc : Chain t)
    {δ : (model N).env (.base .loc :: B :: Γ)} {w : Heap N}
    (h : w ∈ (added v.wk (guardNames B (candidate v hc k L))).sat δ) :
    Pass k (t.ren Ren.wk.lift) δ w (L.wk.wk.at δ) := by
  obtain ⟨⟨γ, b⟩, x⟩ := δ
  obtain ⟨⟨_, g, rfl, hg, hj⟩, hf⟩ := h
  have hh := guard_at hg hf
  rw [pass_ren hc, Model.renEnv_lift, Model.renEnv_wk]
  have e : L.wk.wk.at ((γ, b), x) = L.at γ := by funext a; rw [LTyR.at_wk, LTyR.at_wk]
  rw [e]
  apply hh
  change Join (Heap.single x ((model N).val v.wk (γ, b))) g w at hj
  rwa [Tm.wk, Model.val_ren, Model.renEnv_wk] at hj

end SSA.TypedCompleteness.Chains.Proofs
