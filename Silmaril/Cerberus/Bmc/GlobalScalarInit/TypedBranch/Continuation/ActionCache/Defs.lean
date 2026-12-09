module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

open Core CoreAdapter Preexec

structure Visit where
  fuel : Nat
  path : Path
  body : Body

/-- Effect children in action traversal order, including virtual children
looked up by the UID of their `save` or `run` occurrence. -/
def children (s : Scope) (p : Path) : Body → Option (List (Path × Body))
  | .mk _ e => do
    match e with
    | .pure _ | .action _ => return []
    | .bound x | .let_ _ _ x => return [(child p 0,x)]
    | .if_ _ l r | .sseq _ l r | .wseq _ l r => return [(child p 0,l),(child p 1,r)]
    | .save .. | .run .. => return [(child p 0,← s.expansion p)]
    | .nd xs | .unseq xs => return xs.zipIdx.map (fun (x,i) => (child p i,x))
    | .case_ _ xs => return xs.zipIdx.map (fun ((_,x),i) => (child p i,x))
    | _ => none

/-- The action pass writes once per expanded expression, after all child
writes. This includes empty lists and both the inline child's entry and its
`save`/`run` occurrence's entry. No order-pass input is read here. -/
def visits (s : Scope) : Nat → Path → Body → Option (List Visit)
  | 0, _, _ => none
  | n+1, p, b => do
    let below ← (← children s p b).mapM (fun (q,x) => visits s n q x)
    return below.flatten ++ [⟨n+1,p,b⟩]

abbrev Write := Nat × List ActionId
abbrev Table := List Write

/-- Reuse the guard evaluator at each occurrence rather than maintaining a
second implementation of its equations. All emitted IDs are kept, including
inactive arms and the right-hand side of a dropping sequence. -/
def write (s : Scope) (v : Visit) : Option Write := do
  let uid ← s.uid v.path
  let out ← eval s v.fuel v.path v.body
  return (uid,out.actions.map Prod.fst)

/-- Keep the write log in upstream postorder; reject any reused occurrence
UID, even if the two writes happen to have identical values. -/
def derive (s : Scope) (fuel : Nat) (path : Path) (body : Body) : Option Table := do
  let log ← (← visits s fuel path body).mapM (write s)
  if (log.map Prod.fst).Nodup then some log else none

/-- No existing map entry is needed for any ID written by this traversal. -/
def Table.cache (t : Table) (i : Nat) : Option (List ActionId) := t.lookup i

/-- A local reconciliation premise for an order read: its UID and list are
witnessed by one independently evaluated source visit. It does not mention
cache lookup, order edges, or guard equivalence. -/
def ReadOrigin (s : Scope) (vs : List Visit) (r : Write) : Prop :=
  ∃ v ∈ vs, ∃ e : Eval,
    s.uid v.path = some r.1 ∧ eval s v.fuel v.path v.body = some e ∧ e.actions.map Prod.fst = r.2

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
