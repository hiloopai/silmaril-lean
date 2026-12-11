module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Equations
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Deriving the client observations of the joint model -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Named

open Lem
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] specialized group after Table.entry Table.erase
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.checked ToIsabelle.Variant.Indexed.Example.g

variable {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none)

theorem bound_constructors :
    List.Forall₂ (Client.Binds specialized (Table.link (library B hv hk)) Table.erase (group B hv hk).intro.target)
      Table.constructors routes.val := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  all_goals exact ⟨rfl, rfl, by lem_rfl, by lem_rfl⟩

theorem bound_clients :
    List.Forall₂ (Client.Binds specialized (Table.link (library B hv hk)) Table.erase (parent (library B hv hk)))
      Table.clients plan.val := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  all_goals exact ⟨rfl, rfl, by lem_rfl, by lem_rfl⟩

variable (K : KernelModel (pins B hv hk).ops)
  (std : @FromLem.Standard _ world.types (library B hv hk) K.families)
  (ct : ∀ σ, Implements (group B hv hk).intro.bindings (group B hv hk).exported.layout
    (K.restrict (group B hv hk).intro.target) σ)
  (prim : ∀ r ∈ Table.primitives, Table.ok (library B hv hk) K r)

include ct in
theorem constructors_agree : ∀ r ∈ Table.constructors, Table.ok (library B hv hk) K r := by
  let q := group B hv hk
  have a := q.intro.mapped q.exported q.lengthFree (K.restrict q.intro.target) (by rintro _ ⟨i, c⟩ σ; exact ct σ i c)
  exact (Client.agrees_iff (bound_constructors B hv hk)).mp a

include ct prim in
theorem inputs : ∀ r ∈ Table.imports, Table.ok (library B hv hk) K r :=
  List.forall_mem_append.mpr ⟨constructors_agree B hv hk K ct, prim⟩

include std ct in
theorem clients_iff : (∀ r ∈ Table.clients, Table.ok (library B hv hk) K r) ↔
    (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target) := by
  have e := Client.agrees_iff (K := K) (bound_clients B hv hk)
  exact ⟨fun h => ⟨std, ct, e.mpr h⟩, fun h => e.mp h.observations⟩

include std ct prim in
/-- No agreement hypothesis for the client names. These equations in
the *same* sorted interpretation are necessary as well as sufficient. -/
theorem joint_iff : Table.Laws (library B hv hk) K ↔
    (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target) :=
  (Table.laws_iff _ _ std (inputs B hv hk K ct prim)).trans (clients_iff B hv hk K std ct)

/-- Both signs in the independent sorted model itself. -/
theorem joint_outcomes (ok : (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target)) :
    (kernelRoom _).Sat (.mk K) (sentence (positive B hv hk)).lower ∧
    ¬(kernelRoom _).Sat (.mk K) (sentence (negative B hv hk)).lower := by
  have st : @FromLem.Standard _ world.types (library B hv hk) K.families := ok.standard
  erw [sat_lower, sat_lower, sentence, Mapping.claim_run _ _ _ _ _ _ st (ok.observations.uses _ _),
    sentence, Mapping.claim_run _ _ _ _ _ _ st (ok.observations.uses _ _), miss_false]
  exact ⟨hit_holds, Bool.false_ne_true⟩

include std ct prim in
/-- Both signs, in the sorted model itself. -/
theorem checked_outcomes (laws : Table.Laws (library B hv hk) K) :
    (kernelRoom _).Sat (.mk K) (sentence (positive B hv hk)).lower ∧
    ¬(kernelRoom _).Sat (.mk K) (sentence (negative B hv hk)).lower :=
  joint_outcomes B hv hk K ((joint_iff B hv hk K std ct prim).mp laws)

/-- A single sorted model witnesses the hypotheses, including the
primitive coordinates and all constructor implementations. -/
theorem consistent (sep : B.Separated) :
    ∃ K : KernelModel (pins B hv hk).ops,
      (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target) ∧
      (∀ r, Table.ok (library B hv hk) K r) ∧
      ∀ u : Client.Row specialized (Table.link (library B hv hk)) Table.erase, (kernelRoom _).Sat (.mk K) u.equation.lower :=
  Client.published (group B hv hk) plan ((pins B hv hk).separated ((vp B hv).separated sep))
    (Table.injective _) (bound_constructors B hv hk) (bound_clients B hv hk)

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Named
