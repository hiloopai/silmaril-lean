module

public import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Adapt

/-! # Two contracts with the same closed discrimination power -/

public section

namespace SSA.ContextsComparison.Reindex.Proofs

open Nom Ref SepAlg SSA.Std Observed
open scoped ProdAlg

noncomputable section


local instance : SepAlg (Tok ℤ T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ T.Fml)).toSepAlg
local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg
local instance : SepAlg (LPart ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (LPart ℤ (Heap ℤ) T.Fml)).toSepAlg

variable {γ : (model ℤ).env Δ} {w : Heap ℤ} {p : Part ℤ (Heap ℤ) T.Fml} {o : Obs}

private theorem val_at {n : ℕ} (h : w ∈ (cell n).sat γ) :
    w.val γ.1.2 = some (.num n) := by
  rw [cell, mem_pt, val_var_s, Std.val_var_z, val_numT] at h
  exact h.symm ▸ single_val_self _ _

theorem can_recover : Accepts recover (L Δ) pre (L Δ) cells := by
  rintro γ p o ⟨h | h, ht, _⟩
  · exact ⟨.num 0, val_at h, .inl ⟨h, ht, rfl⟩, fun _ _ => ⟨∅, trivial⟩⟩
  · refine ⟨.num 1, val_at h, .inr ?_, fun _ _ => ⟨∅, trivial⟩⟩
    exact ⟨(p, Obs.none), (emp, Obs.obs ⊤ ∅), ⟨h, ht, rfl⟩, ⟨rfl, rfl⟩,
      join_emp p, Obs.join_none_left _⟩

theorem can_retain : Accepts retain (L Δ) cells (L Δ) pre := by
  rintro γ p o (⟨h, ht, _⟩ | ⟨x, y, ⟨h, ht, _⟩, hi, hj⟩)
  · exact ⟨.num 0, val_at h, ⟨.inl h, ht, rfl⟩, fun _ _ => ⟨∅, trivial⟩⟩
  · have ep : p = x.1 := join_func hj.1 (hi.1.symm ▸ join_emp _)
    subst p
    exact ⟨.num 1, val_at h, ⟨.inr h, ht, rfl⟩, fun _ _ => ⟨∅, trivial⟩⟩

theorem ctxEq_iff (r t : ContextHoles.Filling T Δ (.arr .unit)) :
    Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) pre) ∅ r.toFill t.toFill ↔
      Pool.Fill.CtxEq (model ℤ).Mt T.sem (regTy (L Δ) cells) ∅ r.toFill t.toFill :=
  ⟨ctxEq can_recover, ctxEq can_retain⟩

theorem represents_iff {H : Ctx sig} {l : sig.LTy} (C : CCtx T Δ (.arr .unit) H l .reg)
    (J : LTyR T.parts H l) (δ : (model ℤ).env H) (o : Obs) {D : Finset ℤ} {u : Heap ℤ}
    (hu : supp u ⊆ D) :
    (∃ Φ, Represents (L Δ) pre C J δ o D u Φ) ↔
      (∃ Ψ, Represents (L Δ) cells C J δ o D u Ψ) :=
  ⟨fun ⟨_, h⟩ => ⟨_, represents can_retain h hu⟩, fun ⟨_, h⟩ => ⟨_, represents can_recover h hu⟩⟩

end

end SSA.ContextsComparison.Reindex.Proofs
