module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ActionCacheAlignment

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

open Core CoreAdapter

/-- At the same remaining fuel, successful evaluation and order resolution
agree on every static ID, and every order request names the result of its
actual child visit. No cache or UID uniqueness is required for this lemma. -/
theorem align (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Order.Tree)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t) :
    ∃ vs, visits s n p body = some vs ∧ Aligned s vs e t :=
  alignProof s n p body e t he ht

/-- A successful source-derived cache meets every order read. The cache
builder has already checked freshness of occurrence UIDs; distinct emitted
IDs are separately needed by order replay. -/
theorem replay_derived (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Order.Tree) (cache : Table)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t)
    (hc : derive s n p body = some cache) (nd : t.plan.ids.Nodup) :
    e.actions.map Prod.fst = t.plan.ids ∧ t.replay cache.cache = some t.plan := by
  obtain ⟨vs,hv,a⟩ := align s n p body e t he ht
  exact ⟨a.ids,replay_of_origins s n p body vs cache hv hc t nd a.origins⟩

/-- Alignment can be lifted into a containing traversal's visits without
changing the occurrence's path, syntax, or remaining fuel. -/
theorem Aligned.lift {s : Scope} {xs ys : List Visit} {e : Eval} {t : Order.Tree}
    (a : Aligned s xs e t) (sub : xs ⊆ ys) : Aligned s ys e t := by
  refine ⟨a.ids,fun r hr => ?_⟩
  obtain ⟨v,hv,out,hu,he,ids⟩ := a.origins r hr
  exact ⟨v,sub hv,out,hu,he,ids⟩

theorem visits_root {s : Scope} {n : Nat} {p : Path} {body : Body} {vs : List Visit}
    (h : visits s n p body = some vs) : (⟨n,p,body⟩ : Visit) ∈ vs :=
  rootVisit h

/-- The sequence's log records both child logs before the enclosing visit. -/
theorem visits_strong (s : Scope) (n : Nat) (p : Path) (ann : List Annot) (pat : Pattern Sym)
    (l r : Body) (vs : List Visit) (h : visits s (n+1) p (.mk ann (.sseq pat l r)) = some vs) :
    ∃ ls rs, visits s n (child p 0) l = some ls ∧ visits s n (child p 1) r = some rs ∧
      vs = ls ++ rs ++ [⟨n+1,p,.mk ann (.sseq pat l r)⟩] :=
  strongVisitsProof s n p ann pat l r vs h

/-- A successful strong sequence contains its right child's whole visit
log at the actual remaining fuel. -/
theorem visits_strong_right (s : Scope) (n : Nat) (p : Path) (ann : List Annot) (pat : Pattern Sym)
    (l r : Body) (vs : List Visit) (h : visits s (n+1) p (.mk ann (.sseq pat l r)) = some vs) :
    ∃ rs, visits s n (child p 1) r = some rs ∧ rs ⊆ vs :=
  rightProof s n p ann pat l r vs h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
