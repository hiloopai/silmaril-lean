module

public import Silmaril.SSA.SSAClosure.Higher.Defs

/-! Lexical creation and typed calls with an explicit return address. -/

public section

namespace SSA.Closure.Proofs

variable {M : Schema} {R : M.T} {Γ : Ctx M.sig} (I : Runtime M)

private theorem weaken {A B : M.T} (v : Ord.Val M.sig Γ A) (γ : I.ctx Γ) (x : I.val B) :
    I.model.interpP (v.ren (Ren.wk (A := B))).tm (γ, x) = I.model.interpP v.tm γ := by
  rw [Ord.Val.tm_ren, I.model.interpP_ren, I.model.ren_wk]
  rfl

private theorem transport {A B : M.T} (h : A = B) (v : Ord.Val M.sig Γ A) (γ : I.ctx Γ) :
    I.model.interpP ((h ▸ v) : Ord.Val M.sig Γ B).tm γ = h ▸ (I.model.interpP v.tm γ) := by
  cases h
  rfl

theorem apply_eval {k j : M.Kind} {A : M.T} (abi : .prod A (M.code j) = M.arg k)
    (f : Ord.Val M.sig Γ (M.code k)) (a : Ord.Val M.sig Γ A)
    {E : Ctx M.sig} (after : M.Site j E) (ρ : Ren E Γ) (γ : I.ctx Γ) :
    (Body.apply (R := R) abi f a after ρ).eval I γ =
      {Sum.inr (resume (I.model.interpP f.tm γ)
        (abi ▸ (I.model.interpP a.tm γ, I.close after ρ γ)))} := by
  rw [Body.apply, Body.eval, Body.eval]
  erw [weaken I, transport I, Ord.Val.tm, Interp.interpP, Ord.Val.tm, Interp.interpP, Interp.var_z]
  change ({Sum.inr (resume (I.model.interpP f.tm γ) (abi ▸
    (I.model.interpP (a.ren (Ren.wk (A := M.code j))).tm (γ, I.close after ρ γ), I.close after ρ γ)))} : Set (Outcome I R)) = _
  erw [weaken I]

open Scope

variable {B C : Type} [Fintype B] [DecidableEq B] {N : M.sig.Ty → Type}
  (P : Parameters.Higher.Program B C) (all : List (Option B)) (bind : Option B → Sigma N)
  {b : B} {n : Option B}

theorem fields_sub (ref : Sum.inr b ∈ P.names n) :
    fields P all bind (some b) ⊆ bind n :: fields P all bind n := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨ha, hl⟩ := (mem_captures all).mp hx
  by_cases h : x = n
  · subst x
    exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, ?_, rfl⟩)
    exact (mem_captures all).mpr ⟨ha, .back ref hl h⟩

theorem fields_exact (covers : ∀ x, x ∈ all) (distinct : Function.Injective bind) (x : Option B) :
    bind x ∈ fields P all bind n ↔ x ∈ P.flow.live n := by
  simp only [fields, List.mem_map, mem_captures, distinct.eq_iff, exists_eq_right]
  exact and_iff_right (covers x)

end SSA.Closure.Proofs
