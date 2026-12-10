module

public import Silmaril.Logic.Lem.Library.Structural.Source.Defs

public section
namespace Silmaril.Logic.Lem.Library.Structural.Source.Proofs
open Core Datatype

variable {H : Header}

theorem fields_injective : Function.Injective (fields (H := H)) := by
  rintro ⟨n,f⟩ ⟨m,g⟩ eq
  have : n = m := by simpa [fields] using congrArg List.length eq
  subst m
  exact congrArg (Layout.mk n) (List.ofFn_injective eq)

theorem body_injective : Function.Injective (body (H := H)) := by
  intro a b e
  cases a <;> cases b <;> simp only [body, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, eq⟩ := e
    congr 1
    exact funext fun i => fields_injective (congrFun (List.ofFn_injective eq) i)
  · obtain ⟨rfl, eq⟩ := e
    congr 1
    exact List.ofFn_injective eq

theorem shape_injective : Function.Injective (shape (H := H)) := by
  rintro ⟨a⟩ ⟨b⟩ e
  exact congrArg Datatype.Group.mk (funext fun i => body_injective (congrFun (List.ofFn_injective e) i))

end Silmaril.Logic.Lem.Library.Structural.Source.Proofs
