module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Encoding
import Silmaril.Logic.Smt.DPLLT.Clausification.Thms
import Silmaril.Logic.Smt.Convention.Thms
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs

open Calculus

variable {U : Type} {A : Uflia.Signature U} {s : Skeleton A}
variable {σ : Trail (atoms s)}

private theorem query_literal (l : Literal (atoms s)) (hl : l ∈ σ)
    (i : s.atoms.Index) (hi : variableAt s l.atom = i.val + 1) :
    (⟨i, l.positive⟩ : Literal s.atoms) ∈ projectQuery s σ := by
  apply List.mem_filterMap.mpr
  refine ⟨dimacs s l, List.mem_map_of_mem hl, ?_⟩
  simp [Skeleton.theoryLiteral?, hi, i.isLt]

theorem query_holds (M : Uflia.Model (signature A)) (h : σ.Holds M) :
    (projectQuery s σ).Holds (M.reduct (inclusion A)) := by
  apply s.projectTrail_holds (assignment_realizes s M)
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact (literal_eval M k).symm.trans (h k hk)

private theorem gateValues_eq (distinct : (σ.map (·.atom)).Nodup)
    (l : Literal (atoms s)) (hl : l ∈ σ) :
    gateValues s σ (variableAt s l.atom) = l.positive := by
  have same : ∀ k ∈ σ, variableAt s k.atom = variableAt s l.atom → k = l :=
    fun k hk eq => List.inj_on_of_nodup_map distinct hk hl (variableAt_injective s eq)
  apply Bool.eq_iff_iff.mpr
  simp only [gateValues, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨k, hk, eq, hp⟩ => same k hk eq ▸ hp, fun hp => ⟨l, hl, rfl, hp⟩⟩

theorem expand_holds (distinct : (σ.map (·.atom)).Nodup) (M : Uflia.Model A)
    (h : (projectQuery s σ).Holds M) :
    σ.Holds (expand M (gateValues s σ)) := by
  let N := expand M (gateValues s σ)
  intro l hl
  change N.eval (liftLiteral (atoms s) l).toFormula = true
  rw [literal_eval N l]
  simp only [SAT.Lit.eval, dimacs_var, dimacs_pos, beq_iff_eq, assignment]
  have hg := gateValues_eq distinct l hl
  cases hv : variableAt s l.atom with
  | zero => exact (Nat.ne_of_gt (variableAt_pos l.atom) hv).elim
  | succ v =>
    by_cases hi : v < s.atoms.formulas.size
    · let i : s.atoms.Index := ⟨v, hi⟩
      have hp := (holds_trail_iff (project_realizes s.atoms M)
        (projectQuery s σ)).mp h ⟨i, l.positive⟩ (query_literal l hl i hv)
      simp only [SAT.Lit.eval, abstractLiteral_var, abstractLiteral_pos, project, i.isLt,
        dite_eq_left, beq_iff_eq] at hp
      change N.eval (formula s (i.val + 1)) = l.positive
      rw [formula_atom, Uflia.Model.eval_map, reduct_expand]
      exact hp
    · simp only [formula, dite_eq_right hi]
      change gateValues s σ (v + 1) = l.positive
      simpa only [hv] using hg

theorem query_total (h : Total σ) : Total (projectQuery s σ) := by
  intro i hi
  let j := indexOf s (i.val + 1) (atom_mem_variables i)
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false (h j))
  have eq : l.atom = j := beq_iff_eq.mp e
  have hm := query_literal l hl i (by rw [eq, variableAt_indexOf])
  have hit : ((projectQuery s σ).any fun l => l.atom == i) = true :=
    List.any_eq_true.mpr ⟨⟨i, l.positive⟩, hm, by simp⟩
  simp [Fresh, hit] at hi

private theorem nodup_cons_of_fresh {l : Literal (atoms s)}
    (h : (σ.map (·.atom)).Nodup) (fresh : Fresh σ l.atom) :
    ((l :: σ).map (·.atom)).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, h⟩
  rintro hm
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp hm
  have hit : (σ.any fun k => k.atom == l.atom) = true :=
    List.any_eq_true.mpr ⟨k, hk, by simp [eq]⟩
  simp [Fresh, hit] at fresh

theorem live_nodup {F : Problem (atoms s)} {start leaf : Trail (atoms s)}
    (h : Search.LiveLeaf F start leaf) (nd : (start.map (·.atom)).Nodup) :
    (leaf.map (·.atom)).Nodup := by
  induction h with
  | here => exact nd
  | @descend start child leaf hchild _ ih =>
    apply ih
    cases hs : Search.step F start with
    | conflict | leaf => simp [hs, Search.Step.children] at hchild
    | unit C l hC unit =>
      have he : child = l :: start := by simpa [hs, Search.Step.children] using hchild
      subst child
      exact nodup_cons_of_fresh nd unit.1
    | split l fresh =>
      rcases (show child = l :: start ∨ child = opposite l :: start from
        by simpa [hs, Search.Step.children] using hchild) with rfl | rfl
      · exact nodup_cons_of_fresh nd fresh
      · exact nodup_cons_of_fresh nd fresh

theorem entails_of_refutation {Γ : Uflia.Problem A} {goal : Uflia.Formula A}
    (refutes : (Uflia.room A).Unsatisfiable (sourceTheory (negatedGoal Γ goal))) :
    (Uflia.room A).Entails (sourceTheory Γ) goal := by
  intro M holds
  by_contra fails
  apply refutes
  refine ⟨M, fun φ hφ => ?_⟩
  rcases List.mem_cons.mp hφ with rfl | hφ
  · exact (Uflia.Convention.holds_neg M goal).2 fails
  · exact holds φ hφ

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs
