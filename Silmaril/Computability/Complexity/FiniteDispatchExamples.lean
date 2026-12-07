module

public import Silmaril.Computability.Complexity.FiniteDispatch

@[expose] public section

namespace Silmaril.Computability.Complexity

def twoTable : DispatchTable 1 2 2 := fun i =>
  if i = (0 : Fin 2) then Sum.inl none else Sum.inr (Sum.inl (0, 1, 0))

example : twoTable 0 = Sum.inl none := by simp [twoTable]

example : twoTable 1 = Sum.inr (Sum.inl (0, 1, 0)) := by simp [twoTable]

example :
    dispatchStep (states := 1) twoTable ⟨some 1, 0, fun _ => []⟩ =
      some (⟨some 0, 0, fun _ => [1]⟩ : DispatchConfig 1 2 2 1) := by
  simp [dispatchStep, twoTable, replaceStack]
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp

example :
    (dispatchStep (states := 1) twoTable ⟨some 0, 0, fun _ => []⟩) =
      some ⟨none, 0, fun _ => []⟩ := by
  simp [dispatchStep, twoTable]

example {α : Type} [Primcodable α] {n : Nat} :
    Computable (fun p : FiniteTable α n × Fin n => p.1 p.2) :=
  finiteTable_eval_computable

end Silmaril.Computability.Complexity
