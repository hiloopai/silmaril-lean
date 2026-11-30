module

public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Defs
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.NamedFunctions.FixedPoint

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Proofs

open Data.Tagged

universe u

private theorem eval_eq_foldl (d : Definition.{u}) (policy : Unspecified.{u})
    (i : Nat) (hi : i ≤ d.steps.length) :
    d.eval policy i hi =
      (d.steps.take i).foldl (fun previous step => step.apply policy previous) d.base := by
  induction i with
  | zero => rw [Definition.eval]; rfl
  | succ i ih =>
      rw [Definition.eval, List.take_succ_eq_append_getElem (by omega), List.foldl_append]
      exact congrArg (d.steps[i].apply policy) (ih (by omega))

theorem vmem_eq_foldl (policy : Unspecified.{u}) (wmem : Value.{u}) (entries : List Value.{u}) :
    vmem policy wmem entries =
      entries.foldl (fun previous entry => (vmemStep policy entry).apply policy previous) wmem := by
  let d := vmemDefinition policy wmem entries
  have h : entries.length = d.steps.length := by simp [d, vmemDefinition]
  have hLookup := graph_lookup (d := d) (policy := policy) (i := entries.length) h.le
  unfold vmem
  rw [Value.apply_function policy (Graph.lookup_eq_some.mp hLookup), eval_eq_foldl,
    List.take_of_length_le h.ge]
  exact List.foldl_map

end Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Proofs
