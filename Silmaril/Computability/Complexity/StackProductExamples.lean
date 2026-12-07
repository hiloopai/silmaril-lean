module

public import Silmaril.Computability.Complexity.StackProduct

@[expose] public section

namespace Silmaril.Computability.Complexity

example :
    (stackUpdate (List.Vector.ofFn (fun _ : Fin 2 => [0])) 1 [1]).get 1 = [1] := by
  simp [stackUpdate]

example :
    (stackUpdate (List.Vector.ofFn (fun _ : Fin 2 => [0])) 1 [1]).get 0 = [0] := by
  simp [stackUpdate]

example {n : Nat} :
    Computable (fun p : StackProduct n × Fin n × List Nat =>
      stackUpdate p.1 p.2.1 p.2.2) :=
  stackUpdate_computable

end Silmaril.Computability.Complexity
