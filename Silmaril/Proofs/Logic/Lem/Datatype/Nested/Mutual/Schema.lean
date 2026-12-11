module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Model
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
open Positive.Branching

theorem schema_eq {s t : Schema nested} (layout : s.layout = t.layout)
    (eq : HEq (List.ofFn fun i => List.ofFn fun c => List.ofFn (slot s.labels i c))
      (List.ofFn fun i => List.ofFn fun c => List.ofFn (slot t.labels i c))) : s = t := by
  obtain ⟨H, G, ⟨x⟩⟩ := s
  obtain ⟨T, F, ⟨y⟩⟩ := t
  cases layout
  suffices x = y by subst y; rfl
  funext i c j
  have tags := congrFun (List.ofFn_injective (eq_of_heq eq)) i
  have fields := congrFun (List.ofFn_injective tags) c
  exact Subtype.ext (congrFun (List.ofFn_injective fields) j)

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
