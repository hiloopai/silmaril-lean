module

public import Silmaril.Logic.Lem.Datatype.Source.FullSet.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Defs
public import Mathlib.Logic.Function.Basic

public section
namespace Silmaril.Logic.Lem.Datatype.Source.FullSet.Proofs
open Core

theorem noNode {A T : Type*} [Nonempty A] (node : Set (A × T) → T) :
    ¬ Function.Injective node := by
  intro inj
  obtain ⟨a⟩ := ‹Nonempty A›
  apply Function.cantor_injective (fun s : Set T => node (Prod.snd ⁻¹' s))
  intro s t e
  exact Set.ext fun x => Set.ext_iff.mp (inj e) (a, x)

theorem noPredicateNode {A T : Type*} [Nonempty A] (node : ((A × T) → Bool) → T) :
    ¬ Function.Injective node := by
  classical
  intro inj
  apply noNode (fun s : Set (A × T) => node (fun x => decide (x ∈ s)))
  intro s t e
  ext x
  exact decide_eq_decide.mp (congrFun (inj e) x)

theorem rejected {n} {D : TypeModel} (full : Sugar.Sets.Realizes D) (δ : TyEnv n) {self field : Ty n}
    (found : (label? self field).isSome) (node : Val δ field → Val δ self) : ¬ Function.Injective node := by
  obtain ⟨⟨a, eq⟩, _⟩ := Option.isSome_iff_exists.mp found
  have label : Nonempty (Val δ a) := ⟨(a.denote δ).point⟩
  have shape : Val δ field = ((Val δ a × Val δ self) → Bool) :=
    (congrArg (Val δ) eq).trans (Sugar.Sets.carrier full δ _)
  revert node
  rw [shape]
  exact noPredicateNode

end Silmaril.Logic.Lem.Datatype.Source.FullSet.Proofs
