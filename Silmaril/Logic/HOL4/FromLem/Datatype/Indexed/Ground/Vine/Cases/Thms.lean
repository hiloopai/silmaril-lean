module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases.Defs
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.HigherOrder
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Determination by the exhaustive pattern clauses -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine

open Lem
open Lem.Standard.VerifiedTargets.Emitted (Equation)
open scoped Lem.Shallow
attribute [local irreducible] specialized after Table.erase Table.entry Named.group
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.checked ToIsabelle.Variant.Indexed.Example.g
set_option maxRecDepth 30000

namespace Cases

theorem determines : Client.Probe.Determines model probes := Proofs.determines

/-- An always-false reader differs on a Load carrying true. -/
theorem incomplete : ¬ Client.Probe.Determines model [onLeaf, onBack] := Proofs.incomplete

theorem separate : ∀ q ∈ inputs.map (fun r => Table.keys r.sym.val),
    q ∉ Table.clients.map (fun r => Table.keys r.sym.val) ∧ q.thy ≠ "verifyVine" := by decide +kernel

private theorem three {α : Type} {x y z : α} {p : α → Prop} (a : p x) (b : p y) (c : p z) :
    ∀ r ∈ [x, y, z], p r := by simp [a, b, c]

/-- Resolve the exact declaration, allowing clients to use the
monomorphic constant independently of any particular comparison. -/
theorem lookup : ∀ r ∈ Table.clients,
    w.lookup ["Client", (Table.keys r.sym.val).name] = some ⟨r.scheme, Table.erase _ r.sym⟩ :=
  three (by lem_rfl) (by lem_rfl) (by lem_rfl)

variable {O : TypeOps} (L : Library O) (K : KernelModel O)
  (std : @FromLem.Standard O Named.world.types L K.families)

noncomputable def steps : List (Equation (Table.ok L K)) :=
  [(Table.fallenRow L).step std, Client.Probe.step std determines, (Table.budRow L).step std]

theorem schedule : Equation.check Table.eq inputs (steps L K std) Table.clients := by lem_rfl
theorem declared : (steps L K std).map Equation.lhs = Table.clients.reverse := by lem_rfl

attribute [local irreducible] Table.budRow Table.fallenRow probes inputs Table.clients

private theorem steps_laws : (∀ u ∈ steps L K std, u.holds) ↔ Laws L K := by
  simp only [Laws, sentences, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, steps,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, Client.Row.step, Client.Probe.step]
  tauto

include std in
theorem laws_iff (base : ∀ r ∈ inputs, Table.ok L K r) :
    Laws L K ↔ ∀ r ∈ Table.clients, Table.ok L K r := by
  rw [← steps_laws L K std, Equation.holds_iff (schedule L K std) base, ← List.forall_mem_map, declared]
  simp only [List.mem_reverse, and_self]

include std in
/-- The entire value of each qualified client agrees with the actual
linked declaration, including at function types. -/
theorem value (base : ∀ r ∈ inputs, Table.ok L K r) (laws : Laws L K)
    (r : Lem.Core.Ref Table.frag 0) (hr : r ∈ Table.clients)
    {a : Lem.Core.Ty 0} {c : w.frag.Const ⟨0, a⟩}
    (saved : w.lookup ["Client", (Table.keys r.sym.val).name] = some ⟨_, c⟩) :
    HEq (((Table.link L).globals [] r).closed (K.restrict (Table.sig L))) (w.runtime _ c Fin.elim0) :=
  Client.lookup_value std (lookup r hr) saved ((laws_iff L K std base).mp laws r hr)

include std in
theorem higher_order (base : ∀ r ∈ inputs, Table.ok L K r) (laws : Laws L K) :
    (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) HigherOrder.lhs HigherOrder.arg).lower := by
  obtain ⟨V⟩ := Family.vocabulary_exists 0
  exact HigherOrder.of_clients V L K std ((laws_iff L K std base).mp laws)

end Cases

namespace Named

variable {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none)
  (K : KernelModel (pins B hv hk).ops)
  (std : @FromLem.Standard _ world.types (library B hv hk) K.families)
  (ct : ∀ σ, Implements (group B hv hk).intro.bindings (group B hv hk).exported.layout
    (K.restrict (group B hv hk).intro.target) σ)
  (prim : ∀ r ∈ Cases.primitives, Table.ok (library B hv hk) K r)

include std ct prim in
/-- The only library obligations are the two pairs, CONS and NIL. -/
theorem cases_iff : Cases.Laws (library B hv hk) K ↔
    (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target) :=
  (Cases.laws_iff _ _ std (List.forall_mem_append.mpr ⟨constructors_agree B hv hk K ct, prim⟩)).trans
    (clients_iff B hv hk K std ct)

include std ct prim in
theorem cases_outcomes (laws : Cases.Laws (library B hv hk) K) :
    (kernelRoom _).Sat (.mk K) (sentence (positive B hv hk)).lower ∧
    ¬(kernelRoom _).Sat (.mk K) (sentence (negative B hv hk)).lower :=
  joint_outcomes B hv hk K ((cases_iff B hv hk K std ct prim).mp laws)

/-- The same interpretation satisfies all five equations and realizes
every constructor. Fresh type names are supplied by the caller. -/
theorem cases_consistent (sep : B.Separated) :
    ∃ K : KernelModel (pins B hv hk).ops,
      (group B hv hk).Joint plan (K.restrict (group B hv hk).intro.target) ∧
      (∀ r ∈ Cases.primitives, Table.ok (library B hv hk) K r) ∧ Cases.Laws (library B hv hk) K := by
  refine (consistent B hv hk sep).elim fun k h => ?_
  have prim : ∀ r ∈ Cases.primitives, Table.ok (library B hv hk) k r := fun r _ => h.2.1 r
  exact ⟨k, h.1, prim, (cases_iff B hv hk k h.1.standard h.1.constructors prim).mpr h.1⟩

end Named

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine
