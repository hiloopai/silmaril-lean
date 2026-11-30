module

public import Silmaril.Logic.Milawa.Admission.Len.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Admission

public section

namespace Silmaril.Milawa.Admission.Len.Proofs

private theorem runIf {interpret : Interpretation} (base : interpret.BaseCompatible)
    (x y z : Object) : interpret "IF" [x, y, z] = if x = .nil then z else y :=
  base "IF" _ rfl x y z

private theorem runPlus {interpret : Interpretation} (base : interpret.BaseCompatible)
    (x y : Object) : interpret "+" [x, y] = .nat (x.nfix + y.nfix) :=
  base "+" _ rfl x y

private theorem runCdr {interpret : Interpretation} (base : interpret.BaseCompatible)
    (x : Object) : interpret "CDR" [x] = x.cdr :=
  base "CDR" _ rfl x

private theorem runConsp {interpret : Interpretation} (base : interpret.BaseCompatible)
    (x : Object) : interpret "CONSP" [x] = .ofBool x.isCons :=
  base "CONSP" _ rfl x

theorem realizes {event : DefineEvent} {prior : Interpretation}
    (base : prior.BaseCompatible) (shape : sourceShape event = true) :
    event.Realizes (event.assign run prior) := by
  rcases event with ⟨name, formals, raw, term, ordMeasure, appeals⟩
  simp only [sourceShape, Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := shape
  intro values length
  cases values with
  | nil => contradiction
  | cons x rest =>
    cases rest with
    | cons y rest => simp at length
    | nil =>
      simp only [DefineEvent.assign, assignSignature, Term.eval, Term.evalArgs, body, Arguments.ofList,
        List.length_cons, List.length_nil, Nat.zero_add, true_and, ite_true, bindValues,
        List.zip_cons_cons, List.zip_nil_left, List.lookup_cons_self, Option.getD_some]
      simp only [runIf base, runPlus base, runConsp base, runCdr base, run, Object.nfix]
      cases x <;> simp [Object.isCons, Object.ofBool, Object.cdr, Object.nil, value]

theorem rank_decrease {interpret : Interpretation} (base : interpret.BaseCompatible)
    (ordinal : interpret.OrdinalCompatible)
    (rank : ∀ x, interpret "RANK" [x] = .nat x.rank)
    (x : Object) (live : interpret "CONSP" [x] ≠ .nil) :
    interpret "ORD<" [interpret "RANK" [interpret "CDR" [x]], interpret "RANK" [x]] = .symbol "T" := by
  rw [runCdr base, rank, rank, ordinal.2]
  rw [runConsp base] at live
  cases x with
  | symbol | nat => exact False.elim (live rfl)
  | cons head tail =>
    have less : tail.rank < head.rank + tail.rank + 1 := by omega
    simp [Object.cdr, Object.rank, Object.ordLess, Object.nfix, less, Object.ofBool]

theorem source_obligations {event : DefineEvent} (shape : sourceShape event = true) :
    event.obligations = terminationFormulas := by
  rcases event with ⟨name, formals, raw, term, ordMeasure, appeals⟩
  simp only [sourceShape, Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := shape
  rfl

theorem rank_recognized {interpret : Interpretation} (ordinal : interpret.OrdinalCompatible)
    (rank : ∀ x, interpret "RANK" [x] = .nat x.rank) (x : Object) :
    interpret "ORDP" [interpret "RANK" [x]] = .symbol "T" :=
  (congrArg (fun arg => interpret "ORDP" [arg]) (rank x)).trans (ordinal.1 (.nat x.rank))

theorem obligations_valid_of_rank {event : DefineEvent} {interpret : Interpretation}
    (shape : sourceShape event = true) (base : interpret.BaseCompatible)
    (ordinal : interpret.OrdinalCompatible) (rank : ∀ x, interpret "RANK" [x] = .nat x.rank) :
    ∀ f ∈ event.obligations, f.Valid interpret := by
  rw [source_obligations shape]
  simp only [terminationFormulas, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  constructor
  · intro env
    exact rank_recognized ordinal rank (env "X")
  · intro env
    by_cases nil : interpret "CONSP" [env "X"] = .nil
    · exact Or.inr nil
    · exact Or.inl (rank_decrease base ordinal rank (env "X") nil)

end Silmaril.Milawa.Admission.Len.Proofs
