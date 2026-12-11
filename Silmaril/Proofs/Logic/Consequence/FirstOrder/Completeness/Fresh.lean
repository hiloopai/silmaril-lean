module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Rules
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Union

/-! Fresh constants can be abstracted even when they occur in intermediate proof steps. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

variable [∀ n, DecidableEq (S.Op n)]

private def constantsT : Term S k → Finset (S.Op 0)
  | .var _ => ∅
  | .app (n := 0) c _ => {c}
  | .app (n := _ + 1) _ xs => Finset.univ.biUnion fun i => constantsT (xs i)

private def constants : {k : ℕ} → Formula S k → Finset (S.Op 0)
  | _, .eq a b => constantsT a ∪ constantsT b
  | _, .rel _ xs => Finset.univ.biUnion fun i => constantsT (xs i)
  | _, .tt => ∅
  | _, .not p => constants p
  | _, .and p q => constants p ∪ constants q
  | _, .all p => constants p

private theorem term_fixed (σ : Sub S k l) (t : Term S k)
    (h : ∀ c ∈ constantsT t, σ.consts c = constant c) :
    σ.term t = t.subst σ.vars := by
  induction t with
  | var => rfl
  | @app n o xs ih =>
    cases n with
    | zero =>
      exact (h o (by simp [constantsT])).trans (congrArg (Term.app o) (Subsingleton.elim _ _))
    | succ =>
      exact congrArg (Term.app o) (funext fun i =>
        ih i fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))

private theorem form_fixed (σ : Sub S k l) (p : Formula S k)
    (h : ∀ c ∈ constants p, σ.consts c = constant c) :
    σ.form p = p.subst σ.vars := by
  induction p generalizing l with
  | eq a b =>
    exact congrArg₂ Formula.eq (term_fixed σ a (fun c hc => h c (Finset.mem_union_left _ hc)))
      (term_fixed σ b (fun c hc => h c (Finset.mem_union_right _ hc)))
  | rel r xs =>
    exact congrArg (Formula.rel r) (funext fun i =>
      term_fixed σ (xs i) (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)))
  | tt => rfl
  | not _ ih => exact congrArg Formula.not (ih σ h)
  | and _ _ ih iq =>
    exact congrArg₂ Formula.and (ih σ (fun c hc => h c (Finset.mem_union_left _ hc)))
      (iq σ (fun c hc => h c (Finset.mem_union_right _ hc)))
  | all _ ih =>
    apply congrArg Formula.all (ih σ.lift ?_)
    intro c hc
    exact (congrArg Term.shift (h c hc)).trans (Sub.constant_shift _)

private def abstractConst (c : S.Op 0) : Sub S k (k + 1) :=
  ⟨Term.var ∘ Fin.succ, fun d => if d = c then .var 0 else constant d⟩

private theorem abstract_form (c : S.Op 0) (p : Formula S k) (h : c ∉ constants p) :
    (abstractConst c).form p = p.shift :=
  (form_fixed (abstractConst c) p (fun d hd => ite_eq_right (fun (e : d = c) => h (e ▸ hd)))).trans (Sub.rename_form _ _)

private theorem abstract_inst (c : S.Op 0) (p : Formula S (k + 1)) (h : c ∉ constants p) :
    (abstractConst c).form (p.inst (constant c)) = p := by
  let σ := (abstractConst c).comp (Sub.down (k := k) (constant c))
  have hv : σ.vars = Term.var := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact ite_eq_left rfl
  unfold Formula.inst
  rw [← Sub.ofVars_form, ← Sub.down, Sub.comp_form]
  change σ.form p = _
  rw [form_fixed σ p (fun d hd => ite_eq_right (fun (e : d = c) => h (e ▸ hd))), hv, Sub.id_form]

variable [∀ n, DecidableEq (S.Rel n)] [Infinite (S.Op 0)]

/-- A non-provable universal has a non-provable instance at a fresh constant. -/
theorem fresh_instance {g : List (Formula S k)} {p : Formula S (k + 1)}
    (hn : ¬ Proves g (.all p)) : ∃ t, ¬ Proves g (p.inst t) := by
  obtain ⟨c, h⟩ := Infinite.exists_notMem_finset (constants p ∪ g.toFinset.biUnion constants)
  have hp : c ∉ constants p := fun hc => h (Finset.mem_union_left _ hc)
  have hg : g.map (abstractConst c).form = g.map Formula.shift := by
    apply List.map_congr_left
    intro q hq
    exact abstract_form c q (fun hc => h (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hc⟩)))
  refine ⟨constant c, fun d => hn (gen ?_)⟩
  have := replace (abstractConst c) d
  rwa [hg, abstract_inst c p hp] at this

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
