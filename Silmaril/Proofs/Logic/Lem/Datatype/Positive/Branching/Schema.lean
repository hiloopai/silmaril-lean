module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Source
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
open Core
theorem types_inj {H : Header} (ν : Sizes H.lengths) {s : Field H} {x y : Code s}
    (h : x.type ν = y.type ν) : x = y := by
  induction x with
  | atom => cases y; rfl
  | member => cases y; rfl
  | prod x₁ x₂ l r =>
    cases y with
    | prod => exact congrArg₂ Code.prod (l (Ty.prod.inj h).1) (r (Ty.prod.inj h).2)
    | power => cases h
  | list x ih => cases y; exact congrArg Code.list (ih (Ty.list.inj h))
  | power d x ih =>
    cases y with
    | prod => cases h
    | power => exact congrArg (Code.power d) (ih (Ty.arr.inj h).2)

theorem schema_eq {s t : Schema}
    (l : Adapter.Schema.mk s.header s.group = Adapter.Schema.mk t.header t.group) (a : s.slots = t.slots) : s = t := by
  obtain ⟨H, G, ⟨x⟩⟩ := s
  obtain ⟨T, F, ⟨y⟩⟩ := t
  cases l
  suffices x = y by subst y; rfl
  funext i c j
  have row := congrFun (List.ofFn_injective a) i
  have fields := congrFun (List.ofFn_injective row) c
  have e := congrFun (List.ofFn_injective fields) j
  exact types_inj Adapter.anchor (eq_of_heq (Scheme.mk.inj e).2)

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
