module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.TupleShape.Defs

/-! # Inverting the observations of a numeric result type -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
variable {m l n k : Nat} (μ : Assignment l) (τ : Fin m → Core.Ty n) (ν : Assignment k)

private def Solved (s : Slots m l n k) :=
  Solver.Solves s.sizes μ ν ∧ ∀ e ∈ s.types, τ e.1 = e.2.erase ν

private theorem append {s t : Slots m l n k} (a : Solved μ τ ν s) (b : Solved μ τ ν t) :
    Solved μ τ ν (s.append t) :=
  ⟨fun e h => (List.mem_append.mp h).elim (a.1 e) (b.1 e),
   fun e h => (List.mem_append.mp h).elim (a.2 e) (b.2 e)⟩

private theorem fold (xs : List (Slots m l n k)) (s : Slots m l n k)
    (init : Solved μ τ ν s) (rest : ∀ t ∈ xs, Solved μ τ ν t) :
    Solved μ τ ν (xs.foldl Slots.append s) := by
  induction xs generalizing s with
  | nil => exact init
  | cons x xs ih =>
    exact ih _ (append μ τ ν init (rest x (.head _))) (fun t h => rest t (.tail _ h))

private theorem collected (a : Ty m l) (b : Ty n k)
    (h : (a.erase μ).subst τ = b.erase ν) : Solved μ τ ν (collect a b) := by
  induction a generalizing b with
  | param i => simpa [Solved, Solver.Solves, collect, Ty.erase, Core.Ty.subst] using h
  | bool | nat => cases b <;> simp [Solved, Solver.Solves, collect]
  | list a ih =>
    cases b <;> simp only [Ty.erase, Core.Ty.specialize, Core.Ty.subst, reduceCtorEq, Core.Ty.list.injEq] at h
    exact ih _ h
  | prod a b left right | arr a b left right =>
    cases ‹Ty n k› <;> simp only [Ty.erase, Core.Ty.specialize, Core.Ty.subst, reduceCtorEq,
      Core.Ty.prod.injEq, Core.Ty.arr.injEq] at h
    exact append μ τ ν (left _ h.1) (right _ h.2)
  | named c xs ts ih =>
    cases b <;> simp only [Ty.erase, Core.Ty.specialize, Core.Ty.subst, Core.mappedArgs_eq, reduceCtorEq, Core.Ty.named.injEq] at h
    rename_i d ys us
    obtain ⟨rfl, sizes, args⟩ := h
    simp only [collect, ↓reduceDIte]
    apply fold μ τ ν
    · refine ⟨?_, by simp⟩
      intro e mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact congrFun (eq_of_heq sizes) i
    · intro x mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact ih i _ (congrFun (eq_of_heq args) i)

theorem determined {a : Ty m l} {b : Ty n k} {cs : List (Constraint k)}
    (sizes : (Solver.solve? cs (collect a b).sizes).isSome)
    (types : ∀ i, i ∈ (collect a b).types.map Prod.fst) (ok : Satisfies cs ν)
    {μ' : Assignment l} {τ' : Fin m → Core.Ty n}
    (h : (a.erase μ).subst τ = b.erase ν) (h' : (a.erase μ').subst τ' = b.erase ν) :
    μ = μ' ∧ τ = τ' := by
  obtain ⟨s, t⟩ := collected μ τ ν a b h
  obtain ⟨s', t'⟩ := collected μ' τ' ν a b h'
  obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp sizes
  refine ⟨((Solver.solve?_unique eq ν ok μ).mp s).trans ((Solver.solve?_unique eq ν ok μ').mp s').symm, ?_⟩
  funext i
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp (types i)
  exact (t e mem).trans (t' e mem).symm

theorem clear_erase (a : Ty n k) (u v : Assignment k) :
    TupleShape.clear (a.erase u) = TupleShape.clear (a.erase v) := by
  induction a with
  | prod a b left right =>
    cases b <;> simp only [Ty.erase, Core.Ty.specialize, TupleShape.clear] at right ⊢ <;>
      simp only [left, right]
  | _ => simp only [Ty.erase, Core.Ty.specialize, TupleShape.clear, *]

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
