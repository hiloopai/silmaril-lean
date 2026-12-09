module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveSubtypeClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OwnedDerivation CPS.Typing.OwnedDerivation.RecursiveSubtypeClient
open Iris Lifetime Packed

theorem dataSubtype :
    CoreSubtype [(short, [static])] []
      (.recursive (dataBody static) (dataGuard static)) (.recursive (dataBody short) (dataGuard short)) := by
  apply CoreSubtype.recursive
  have edge : LifetimeInclusion [(short, [static])] [] short static := .localParent (parents := [static]) (by simp) (by simp)
  exact .product (.cons .unit (.cons (.sum (.cons .integer (.cons (.owned _ (.shared edge .self)) .nil))) .nil))

theorem dataBodiesDistinct : dataBody static ≠ dataBody short := by
  intro equal
  have lifetime : static = short := by simpa only [dataBody, RecursiveBody.product.injEq, List.cons.injEq,
    RecursiveBody.sum.injEq, RecursiveBody.owned.injEq, RecursiveBody.shared.injEq, and_true, true_and] using equal
  have member : (1 : AtomicLft) ∈ short := Iris.Std.mem_singleton_iff.mpr rfl
  rw [← lifetime] at member
  simp [static] at member

theorem uniqueSelfRejected (κ κ' : Lft) :
    ¬ RecursiveBody.Subtype [] [] .positive (.unique κ .self) (.unique κ' .self) := by
  intro sub
  cases sub with
  | unique _ _ reverse => exact nomatch reverse

private theorem scopedSubtype :
    ScopedType.Subtype [] ⟨[], []⟩ (#v[] : Vector Lft 0) [] .positive
      (.function 1 inputs sourceResult []) (.function 1 inputs targetResult targetEdges) := by
  refine .function ?_ ?_ ?_
  · intro selected call
    let κ := LifetimeRef.resolve ((#v[] : Vector Lft 0) ++ selected) (.bound 0)
    change CallOutlives [] [(κ, static), (call, κ)] [(call, static)]
    intro edge member
    rcases List.mem_singleton.mp member with rfl
    exact .trans (.externalEdge (show (call, κ) ∈ [(κ, static), (call, κ)] by simp))
      (.externalEdge (show (κ, static) ∈ [(κ, static), (call, κ)] by simp))
  · intro selected call
    refine .push .nil (.function ?_ ?_ ?_)
    · intro inner fresh
      exact fun _ member => .externalEdge (List.mem_append_right _ member)
    · intro inner fresh
      exact .push .nil (.data (.owned 1 .self))
    · intro inner fresh
      exact .data (.shared (.refl _) .integer)
  · intro selected call
    let κ := LifetimeRef.resolve ((#v[] : Vector Lft 0) ++ selected) (.bound 0)
    exact .data (.shared (.externalEdge
      (show (κ, static) ∈ [(κ, static), (call, κ)] from List.mem_cons_self)) .self)

theorem callableSubtype :
    FunctionSubtype [] [] (.recursiveCallable sourceSignature) (.recursiveCallable targetSignature) :=
  .recursiveCallable scopedSubtype

theorem callableContext (p : Expr) (frame : OwnedDerivation.Context) :
    ContextIncl [] [] ((p, .function (.recursiveCallable sourceSignature)) :: frame)
      ((p, .function (.recursiveCallable targetSignature)) :: frame) :=
  .frame frame (.slot p (.function callableSubtype))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveSubtypeClient
