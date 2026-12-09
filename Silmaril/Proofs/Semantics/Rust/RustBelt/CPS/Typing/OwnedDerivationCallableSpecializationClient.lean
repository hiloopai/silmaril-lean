module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallableSpecializationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OwnedDerivation
open CPS.Typing.OwnedDerivation.CallableSpecializationClient
open Iris Lifetime Packed

theorem chosen_source (chosen : Vector Lft 1) :
    selection.environment (target.ambient ++ chosen) = #v[chosen[0], static] := by
  apply Vector.ext
  intro i hi
  have positions : i = 0 ∨ i = 1 := by omega
  rcases positions with rfl | rfl
  · simp only [LifetimeSubstitution.environment, Vector.getElem_ofFn]
    exact Vector.getElem_append_right (by decide) (by decide)
  · simp only [LifetimeSubstitution.environment, Vector.getElem_ofFn]
    change (target.ambient ++ chosen)[0] = static
    exact Vector.getElem_append_left (by decide : 0 < target.scope)

theorem specialized :
    RecursiveCallable.Specializes [] [] source target := by
  refine ScopedType.Subtype.specialize selection ?_ ?_ ?_
  · intro chosen call
    let κ := LifetimeRef.resolve (target.ambient ++ chosen) (.bound 1 : LifetimeRef 2)
    let α := LifetimeRef.resolve (target.ambient ++ chosen) (.bound 0 : LifetimeRef 2)
    change CallOutlives [] [(κ, α), (call, κ), (call, κ)] [(call, κ), (call, α)]
    intro edge member
    rcases List.mem_cons.mp member with rfl | last
    · exact .externalEdge (by simp)
    · rcases List.mem_singleton.mp last with rfl
      exact .trans (.externalEdge (show (call, κ) ∈ [(κ, α), (call, κ), (call, κ)] by simp))
        (.externalEdge List.mem_cons_self)
  · intro chosen call
    refine .push .nil (.function ?_ ?_ ?_)
    · intro inner fresh
      exact fun _ member => .externalEdge (List.mem_append_right _ member)
    · exact fun _ _ => .push .nil (.data (.owned 1 .self))
    · exact fun _ _ => .data (.product (.cons (.shared (.refl _) .integer)
        (.cons (.shared (.refl _) .integer) .nil)))
  · intro chosen call
    let κ := LifetimeRef.resolve (target.ambient ++ chosen) (.bound 1 : LifetimeRef 2)
    let α := LifetimeRef.resolve (target.ambient ++ chosen) (.bound 0 : LifetimeRef 2)
    exact .data (.product (.cons (.shared (.refl _) .self) (.cons (.shared
      (.externalEdge (show (κ, α) ∈ [(κ, α), (call, κ), (call, κ)] from List.mem_cons_self))
      .integer) .nil)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallableSpecializationClient
