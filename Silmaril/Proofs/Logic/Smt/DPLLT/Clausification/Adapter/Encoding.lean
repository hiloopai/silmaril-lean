module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Defs
import Silmaril.Logic.Smt.DPLLT.Clausification.Thms
import Silmaril.Logic.SAT.CNF.Thms
import Mathlib.Data.List.Dedup

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs

variable {U : Type} {A : Uflia.Signature U} {s : Skeleton A}

theorem reduct_expand (M : Uflia.Model A) (value : Nat → Bool) :
    (expand M value).reduct (inclusion A) = M := by
  cases M
  rfl

theorem variables_nodup (s : Skeleton A) : (variableTable s).Nodup := by
  simpa only [variableTable, List.nodup_reverse] using List.nodup_dedup
    ((List.range' 1 s.atoms.formulas.size ++ s.cnf.flatMap (fun C => C.map SAT.Lit.var)).reverse)

theorem atom_mem_variables (i : s.atoms.Index) : i.val + 1 ∈ variableTable s := by
  simp only [variableTable, List.mem_reverse, List.mem_dedup, List.mem_append]
  exact Or.inl (List.mem_range'_1.mpr (by omega))

theorem variableAt_indexOf {v : Nat} (h : v ∈ variableTable s) :
    variableAt s (indexOf s v h) = v :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

theorem variableAt_injective (s : Skeleton A) : Function.Injective (variableAt s) := by
  intro i j h
  exact Fin.ext ((variables_nodup s).eq_of_getElem_eq _ _ h)

theorem variableAt_pos (i : (atoms s).Index) : 0 < variableAt s i := by
  have hm : variableAt s i ∈ variableTable s := List.getElem_mem _
  simp only [variableTable, List.mem_reverse, List.mem_dedup, List.mem_append] at hm
  rcases hm with hm | hm
  · have := (List.mem_range'_1.mp hm).1
    omega
  · obtain ⟨C, hC, h⟩ := List.mem_flatMap.mp hm
    obtain ⟨l, hl, eq⟩ := List.mem_map.mp h
    rw [← eq]
    exact Nat.pos_of_ne_zero (fun hz => s.cnf_no_zero C hC ((Int.natAbs_eq_zero.mp hz) ▸ hl))

@[simp] theorem dimacs_var (l : Literal (atoms s)) :
    (dimacs s l).var = variableAt s l.atom := by
  cases h : l.positive <;> simp [dimacs, SAT.Lit.var, h]

@[simp] theorem dimacs_pos (l : Literal (atoms s)) :
    (dimacs s l).pos = l.positive := by
  have h := variableAt_pos l.atom
  cases hp : l.positive <;> simp [dimacs, SAT.Lit.pos, hp, h]

private theorem signed_var_pos (l : SAT.Lit) (hl : l ≠ 0) :
    (if l.pos then Int.ofNat l.var else -(Int.ofNat l.var)) = l := by
  cases l with
  | ofNat n =>
    have hn : n ≠ 0 := fun h => hl (by simp [h])
    simp [SAT.Lit.pos, SAT.Lit.var, Nat.pos_of_ne_zero hn]
  | negSucc n =>
    have hn : SAT.Lit.pos (Int.negSucc n) = false := by simp [SAT.Lit.pos]
    rw [hn]
    rfl

theorem dimacs_problem (s : Skeleton A) :
    (problem s).map (List.map (dimacs s)) = s.cnf := by
  unfold problem
  simp only [List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val s.cnf]
  apply List.map_congr_left
  intro C _
  simp only [List.map_map, Function.comp_apply]
  conv_rhs => rw [← List.attach_map_subtype_val C.val]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, dimacs, variableAt_indexOf]
  exact signed_var_pos l.val (fun h => s.cnf_no_zero C.val C.property (h ▸ l.property))

@[expose] noncomputable def assignment (s : Skeleton A) (M : Uflia.Model (signature A)) : Assignment :=
  fun v => M.eval (formula s v)

@[simp] theorem formula_atom (i : s.atoms.Index) :
    formula s (i.val + 1) = s.atoms.formulas[i].map (inclusion A) := by
  simp [formula, i.isLt]

theorem assignment_realizes (s : Skeleton A) (M : Uflia.Model (signature A)) :
    Realizes s.atoms (M.reduct (inclusion A)) (assignment s M) := by
  intro i
  simp [assignment, Uflia.Model.eval_map]

theorem literal_eval (M : Uflia.Model (signature A)) (l : Literal (atoms s)) :
    M.eval (liftLiteral (atoms s) l).toFormula = (dimacs s l).eval (assignment s M) := by
  rw [eval_liftLiteral (project_realizes (atoms s) M)]
  simp only [SAT.Lit.eval, abstractLiteral_var, abstractLiteral_pos, dimacs_var, dimacs_pos,
    assignment, project, l.atom.isLt, dite_eq_left]
  congr 1
  simp [atoms, variableAt]

theorem problem_holds_iff (M : Uflia.Model (signature A)) :
    (recompose (atoms s) (problem s)).Holds M ↔ s.cnf.eval (assignment s M) = true := by
  rw [← dimacs_problem s, holds_recompose_iff (project_realizes (atoms s) M)]
  simp only [abstract, SAT.CNF.eval, List.all_map]
  apply iff_of_eq
  apply congrArg (· = true)
  apply congrArg (List.all (problem s))
  funext C
  simp only [Function.comp_apply, abstractClause, SAT.Clause.eval, List.any_map]
  apply congrArg (List.any C)
  funext l
  exact (eval_liftLiteral (project_realizes (atoms s) M) l).symm.trans (literal_eval M l)

variable {Γ : Uflia.Problem A} {test : Option (AtomTest A)}

theorem source_of_model (M : Uflia.Model (signature A))
    (h : (recompose (atoms (skeleton Γ test)) (problem (skeleton Γ test))).Holds M) :
    Γ.Holds (M.reduct (inclusion A)) :=
  holds_of_cnf (assignment_realizes _ M) ((problem_holds_iff M).mp h)

theorem model_of_source (M : Uflia.Model A) (h : Γ.Holds M) :
    (recompose (atoms (skeleton Γ test)) (problem (skeleton Γ test))).Holds
      (expand M ((skeleton Γ test).extend (project (skeleton Γ test).atoms M))) := by
  let s := skeleton Γ test
  let τ := s.extend (project s.atoms M)
  have hτ : s.cnf.eval τ = true :=
    (holds_iff_eval_extend (project_realizes s.atoms M)).mp h
  apply (problem_holds_iff _).mpr
  suffices assignment s (expand M τ) = τ by rwa [this]
  funext v
  cases v with
  | zero => rfl
  | succ i =>
    by_cases hi : i < s.atoms.formulas.size
    · let j : s.atoms.Index := ⟨i, hi⟩
      change (expand M τ).eval (formula s (j.val + 1)) = τ (j.val + 1)
      rw [formula_atom, Uflia.Model.eval_map, reduct_expand]
      exact (project_realizes s.atoms M j).trans (s.extend_atoms _ j).symm
    · simp only [assignment, formula, dite_eq_right hi]
      rfl

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs
