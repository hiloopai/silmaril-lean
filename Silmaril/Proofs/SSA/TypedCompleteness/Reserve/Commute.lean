module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Execution

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open TypedCompleteness.Proofs (realize_ren)
variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) {P : Assn (model N) Γ}
  {γ : (model N).env Γ} {w q : Heap N} {b : (model N).ty (sig.etrg f)}

theorem alloc_ok : SEOp.alloc ≠ .ch := fun h => by cases h

theorem late_block (hf : f ≠ .ch) : Block (.prod (sig.etrg f) X) 2 (cost f + 1)
    (realize (model N) (late v)) :=
  .op f v hf (.op .alloc zero alloc_ok (.jump (d := 0) (n := 0) _))

theorem early_block (hf : f ≠ .ch) : Block (.prod (sig.etrg f) X) 2 (1 + cost f)
    (realize (model N) (early v)) :=
  .op .alloc zero alloc_ok (.op f v.wk hf (.jump (d := 0) (n := 0) _))

theorem zero_exit {x : N} (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((model N).act .alloc ((model N).val zero γ)) w {x} x (w.set x (.num 0)) := by
  have h := Core.Proofs.alloc zero hw hg
  rw [zero_val] at h ⊢
  exact h

private theorem move_existing (hf : f ≠ .ch) (ha : f ≠ .alloc)
    (he : (model N).M.Exits ((model N).act f ((model N).val v γ)) w ∅ b q) :
    ¬ (model N).M.Faults ((realize (model N) (late v)).den γ) w ∧
      (model N).M.out ((realize (model N) (late v)).den γ) w =
        (model N).M.out ((realize (model N) (early v)).den γ) w := by
  let δ : (model N).env (sig.etrg f :: Γ) := (γ, b)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp q ∪ supp γ ∪ supp δ : Finset N)
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨⟨⟨hw, hq⟩, hg⟩, hd⟩ := hx
  have he' := extend_atom hf ha he (fun h => hw (Heap.dom_subset_supp w h))
    (fun h => hq (Heap.dom_subset_supp q h)) (.num 0)
  rw [← val_wk (K := X) v γ x] at he'
  let a : Tm sig .pure (X :: sig.etrg f :: Γ) (.prod (sig.etrg f) X) := .pair (.var (.s .z)) (.var .z)
  let c : Tm sig .pure (sig.etrg f :: X :: Γ) (.prod (sig.etrg f) X) := .pair (.var .z) (.var (.s .z))
  have hl := step_run hf he (Finset.disjoint_empty_left _) (last_run alloc_ok
    (zero_exit hq hd) (Finset.disjoint_singleton_left.mpr hd) a)
  have hr := step_run alloc_ok (zero_exit hw hg) (Finset.disjoint_singleton_left.mpr hg)
    (last_run hf he' (Finset.disjoint_empty_left _) c)
  simp only [Finset.empty_union, Finset.union_empty, a, c, Model.val, Model.var] at hl hr
  exact compare_runs (late_block v hf) (early_block v hf) hl hr rfl

theorem prefix_eq (hf : f ≠ .ch)
    (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults ((model N).act f ((model N).val v γ)) w) :
    Eql P (realize (model N) (late v)) (realize (model N) (early v)) := by
  by_cases ha : f = .alloc
  · subst f
    let t : T (X :: X :: Γ) (.prod X X) := .app .stoup (.pair (.var (.s .z)) (.var .z))
    have eq := Exchange.permissive (P := P) v zero (t := t) (.ret _)
    simpa only [Exchange.first, Exchange.second, late, early, t, LTm.ren, Tm.wk,
      Tm.ren, Ren.swap, zero] using eq
  have e : cost f = 0 := by cases f <;> trivial
  refine Core.one (late_block v hf) (early_block v hf) (by rw [e]) ?_
  intro γ w hw
  obtain ⟨_, _, _, _, h⟩ := Existing.Proofs.covered_act ⟨hf, ha⟩ w (ok γ w hw)
  exact move_existing v hf ha (Existing.Proofs.whole h)

theorem commute {r : R N (X :: sig.etrg f :: Γ) A} {d n : ℕ}
    (hr : Block A d n r) (hf : f ≠ .ch) (hp : Exact P) (ok : Safe P (.op f v (.op .alloc zero r))) :
    Eql P (.op f v (.op .alloc zero r)) (.op .alloc zero (.op f v.wk (r.ren Ren.swap))) := by
  obtain ⟨t, _, rfl⟩ := hr.real
  rw [realize_ren]
  have h := prefix_eq v hf (fun _ _ hw => safe_head ok hw)
  exact inline (late_block v hf) (early_block v hf) (split_block hr) (late_beta v t) (early_beta v t)
    hp h (typed (.op f v hf (.op .alloc zero alloc_ok hr)) ok)

end SSA.TypedCompleteness.Reserve.Proofs
