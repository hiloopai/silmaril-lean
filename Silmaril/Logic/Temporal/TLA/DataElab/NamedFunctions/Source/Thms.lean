module

public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.NamedFunctions.Source

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source

open Data Data.Tagged
open Resolution (Site)

universe u

/-- The resolved subtraction at every positive key stays inside the declared
interval and strictly decreases the key. -/
theorem predecessor_key (policy : Tagged.Policy.{u}) (sequence : SequencePolicy.{u})
    (n : Nat) (i : Int) (hi : 0 < i) (hn : i ≤ n) :
    let key := (Sequences.external policy sequence subId 2 (by decide)).apply [.integer i, .integer 1]
    key = .integer (i - 1) ∧ (SetData.intRange.{u} 0 n).mem key ∧ i - 1 < i :=
  Proofs.predecessor_key policy sequence n i hi hn

/-- The predecessor term reads the source endpoint even in an action with
an arbitrary target and arbitrary enclosing witnesses. -/
theorem Predecessor.eval_eq_vmem (p : Predecessor) (policy : Tagged.Policy.{u})
    (invalid : Tagged.CollectionPolicy.{u}) (sequence : SequencePolicy.{u})
    (graph : Unspecified.{u}) (endpoints : Endpoints.EndpointValuation Value.{u})
    (witnesses : Nat → Value.{u}) (entries : List Value.{u})
    (queue : endpoints.source p.queue = .tuple entries) :
    p.term.eval (policy.collectionOperations invalid graph) policy.booleans
        (Sequences.external policy sequence) ⟨endpoints.rigid, endpoints.source⟩
        witnesses endpoints.target = vmem graph (endpoints.source p.base) entries :=
  (Proofs.eval_eq_choose_apply_len p policy invalid sequence graph endpoints witnesses entries queue).trans
    (vmem_eq_choose_apply_len policy.choice graph sequence _ entries).symm

/-- Priming the whole predecessor term reads both its queue and base memory
at the target endpoint. The enclosing rigid and witness assignments stay fixed. -/
theorem Predecessor.eval_prime_eq_vmem (p : Predecessor) (site : Site) (policy : Tagged.Policy.{u})
    (invalid : Tagged.CollectionPolicy.{u}) (sequence : SequencePolicy.{u})
    (graph : Unspecified.{u}) (endpoints : Endpoints.EndpointValuation Value.{u})
    (witnesses : Nat → Value.{u}) (entries : List Value.{u})
    (queue : endpoints.target p.queue = .tuple entries) :
    (Term.prime site p.term).eval (policy.collectionOperations invalid graph) policy.booleans
        (Sequences.external policy sequence) ⟨endpoints.rigid, endpoints.source⟩
        witnesses endpoints.target = vmem graph (endpoints.target p.base) entries :=
  p.eval_eq_vmem policy invalid sequence graph ⟨endpoints.rigid, endpoints.target, endpoints.target⟩
    witnesses entries queue

/-- The same fixed-point equation for the overloads at the original parsed
declaration IDs, with any additional interface interpretations. -/
theorem Predecessor.eval_parsed_eq_vmem (p : Predecessor) (policy : Tagged.Policy.{u})
    (invalid : Tagged.CollectionPolicy.{u}) (sequence : SequencePolicy.{u}) (graph : Unspecified.{u})
    {additional : ExternalSignature} (external : ExternalInterpretation Value.{u} additional)
    (endpoints : Endpoints.EndpointValuation Value.{u}) (witnesses : Nat → Value.{u})
    (entries : List Value.{u}) (queue : endpoints.source p.queue = .tuple entries) :
    (p.termWith (parsedOperators additional)).eval (policy.collectionOperations invalid graph)
        policy.booleans (Sequences.parsedExternal policy sequence external)
        ⟨endpoints.rigid, endpoints.source⟩ witnesses endpoints.target =
      vmem graph (endpoints.source p.base) entries :=
  (Proofs.evalWith_eq_choose_apply_len p policy invalid sequence graph endpoints
    (Proofs.parsedLaws policy sequence external) witnesses entries queue).trans
    (vmem_eq_choose_apply_len policy.choice graph sequence _ entries).symm

/-- Evaluate the admitted source term as the reference CHOOSE equation followed
by the original IN expression. The complete predicate agrees for every candidate. -/
theorem CheckedVMem.eval_eq_choose_apply_len (checked : CheckedVMem) (policy : Tagged.Policy.{u})
    (invalid : Tagged.CollectionPolicy.{u}) (sequence : SequencePolicy.{u})
    (graph : Unspecified.{u}) (endpoints : Endpoints.EndpointValuation Value.{u})
    (entries : List Value.{u}) (queue : endpoints.source checked.predecessor.queue = .tuple entries) :
    checked.eval policy invalid sequence graph endpoints =
      (policy.choice.choose ((vmemDefinition graph (endpoints.source checked.predecessor.base)
        entries).FixedPoint graph)).apply graph (Value.len sequence (.tuple entries)) :=
  (congrArg (fun term => term.eval (policy.collectionOperations invalid graph) policy.booleans
    (Sequences.external policy sequence) ⟨endpoints.rigid, endpoints.source⟩
    (fun _ => .set .empty) endpoints.target) checked.shape).trans
    (Proofs.eval_eq_choose_apply_len checked.predecessor policy invalid sequence graph endpoints _ entries queue)

/-- For a tuple-valued queue the admitted source term denotes the bounded
predecessor computation at the source state. The target valuation is arbitrary. -/
theorem CheckedVMem.eval_eq_vmem (checked : CheckedVMem) (policy : Tagged.Policy.{u})
    (invalid : Tagged.CollectionPolicy.{u}) (sequence : SequencePolicy.{u})
    (graph : Unspecified.{u}) (endpoints : Endpoints.EndpointValuation Value.{u})
    (entries : List Value.{u}) (queue : endpoints.source checked.predecessor.queue = .tuple entries) :
    checked.eval policy invalid sequence graph endpoints =
      vmem graph (endpoints.source checked.predecessor.base) entries :=
  (checked.eval_eq_choose_apply_len policy invalid sequence graph endpoints entries queue).trans
    (vmem_eq_choose_apply_len policy.choice graph sequence _ entries).symm

end Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source
