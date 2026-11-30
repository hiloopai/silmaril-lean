module

import all Std.Sat.AIG.CNF
import all Std.Sat.CNF.Sat
public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
import Silmaril.Logic.SAT.CNF.Thms

/-! The pinned Std encoder exposes the combined equisatisfiability theorem.
The internal lemmas give its two concrete witness maps, needed to keep
the values of the theory atoms fixed. -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Proofs

open Std.Sat

variable {U : Type} {A : Uflia.Signature U}

private theorem var_pos (s : Skeleton A) (j : Nat) : 0 < s.variable j := by
  unfold Skeleton.variable
  split
  · split <;> omega
  · omega

private theorem literal_var (s : Skeleton A) (l : Nat × Bool) :
    (s.literal l).var = s.variable l.1 := by
  cases l with
  | mk i b => cases b <;> simp [Skeleton.literal, SAT.Lit.var]

private theorem literal_pos (s : Skeleton A) (l : Nat × Bool) :
    (s.literal l).pos = l.2 := by
  have h := var_pos s l.1
  cases l with
  | mk i b => cases b <;> simp [Skeleton.literal, SAT.Lit.pos, h]

private theorem eval_cnf (s : Skeleton A) (τ : Assignment) :
    s.cnf.eval τ = (AIG.toCNF s.entry).eval (τ ∘ s.variable) := by
  simp [Skeleton.cnf, SAT.CNF.eval, SAT.Clause.eval, SAT.Lit.eval, Std.Sat.CNF.eval,
    Std.Sat.CNF.Clause.eval, List.all_map, List.any_map, ← Array.all_toList, Function.comp_def,
    literal_var, literal_pos]

public theorem cnf_no_zero (s : Skeleton A) : ∀ C ∈ s.cnf, (0 : SAT.Lit) ∉ C := by
  intro C hC h
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l, _, hl⟩ := List.mem_map.mp h
  have hv := literal_var s l
  rw [hl] at hv
  exact (Nat.ne_of_gt (var_pos s l.1)) hv.symm

public theorem extend_atoms (s : Skeleton A) (τ : Assignment) (i : s.atoms.Index) :
    s.extend τ (i.val + 1) = τ (i.val + 1) := by
  simp [Skeleton.extend, i.isLt]

private theorem extend_aux (s : Skeleton A) (τ : Assignment) (j : Nat)
    (hj : j < s.entry.aig.decls.size) :
    s.extend τ (s.atoms.formulas.size + j + 1) =
      AIG.denote (s.atomAssignment τ) ⟨s.entry.aig, ⟨j, false, hj⟩⟩ := by
  have h : ¬ s.atoms.formulas.size + j < s.atoms.formulas.size := by omega
  simp [Skeleton.extend, h, Nat.add_sub_cancel_left, hj]

private theorem extend_node (s : Skeleton A) (τ : Assignment) (j : Nat)
    (hj : j < s.entry.aig.decls.size) :
    s.extend τ (s.variable j) = AIG.denote (s.atomAssignment τ) ⟨s.entry.aig, ⟨j, false, hj⟩⟩ := by
  rw [Skeleton.variable, Array.getElem?_eq_getElem hj]
  cases he : s.entry.aig.decls[j] with
  | «false» => exact extend_aux s τ j hj
  | gate => exact extend_aux s τ j hj
  | atom i =>
    simp only
    split
    next hi =>
      rw [AIG.denote_idx_atom he]
      simp [Skeleton.atomAssignment, hi, extend_atoms s τ ⟨i, hi⟩]
    next => exact extend_aux s τ j hj

private theorem ref_value (entry : AIG.Entrypoint Nat) (v : Nat → Bool) :
    AIG.denote v entry =
      (AIG.denote v ⟨entry.aig, ⟨entry.ref.gate, false, entry.ref.hgate⟩⟩ == !entry.ref.invert) := by
  rcases entry with ⟨aig, ⟨j, b, hj⟩⟩
  cases b <;> simp [AIG.denote]

/-- The extension reads each gate under the supplied atom valuation. -/
public theorem eval_extend (s : Skeleton A) (τ : Assignment) :
    s.cnf.eval (s.extend τ) = AIG.denote (s.atomAssignment τ) s.entry := by
  rw [eval_cnf, AIG.toCNF, Std.Sat.CNF.eval_add]
  have h := (AIG.toCNF' s.entry (.empty s.entry.aig)).inv
    (s.atomAssignment τ) (s.extend τ ∘ s.variable) (extend_node s τ)
  rw [Std.Sat.CNF.sat_def] at h
  rw [h, Bool.and_true]
  simp only [Std.Sat.CNF.Clause.eval_add, Std.Sat.CNF.Clause.eval_empty,
    Bool.or_false, Function.comp_def, extend_node s τ _ s.entry.ref.hgate, ref_value s.entry]

private theorem projected_atom (s : Skeleton A) (τ : Assignment) (i : Nat)
    (hi : i < s.atoms.formulas.size) (hm : i ∈ s.entry.aig) :
    AIG.toCNF.projectLeftAssign s.entry.aig (τ ∘ s.variable) i = τ (i + 1) := by
  rw [AIG.mem_def, Array.mem_iff_getElem] at hm
  obtain ⟨j, hj, hd⟩ := hm
  rw [AIG.toCNF.projectLeftAssign_atom hd]
  simp [Skeleton.variable, Array.getElem?_eq_getElem hj, hd, hi]

/-- A satisfying assignment recovers an AIG valuation with the same
values at all in-range graph atoms. -/
public theorem cnf_project (s : Skeleton A) (τ : Assignment) (h : s.cnf.eval τ = true) :
    ∃ v : Nat → Bool, (∀ i, i < s.atoms.formulas.size → i ∈ s.entry.aig → v i = τ (i + 1)) ∧
      AIG.denote v s.entry = true := by
  let v := AIG.toCNF.projectLeftAssign s.entry.aig (τ ∘ s.variable)
  refine ⟨v, projected_atom s τ, ?_⟩
  cases hv : AIG.denote v s.entry with
  | true => rfl
  | false =>
    have hf := AIG.toCNF'.denote_as_go (assign := τ ∘ s.variable)
      (aig := s.entry.aig) (start := s.entry.ref.gate) (inv := s.entry.ref.invert)
      (h1 := s.entry.ref.hgate) hv
    rw [eval_cnf, AIG.toCNF, AIG.toCNF'] at h
    rw [hf] at h
    cases h

end Silmaril.Logic.Smt.DPLLT.Clausification.Proofs
