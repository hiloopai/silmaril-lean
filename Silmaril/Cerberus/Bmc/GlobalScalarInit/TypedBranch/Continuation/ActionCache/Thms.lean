module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ActionCache

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

open Core CoreAdapter

/-- A successful derivation gives the exact full action list for each source
visit, not just a set or its active subsequence. -/
theorem lookup_visit (s : Scope) (fuel : Nat) (p : Path) (body : Body) (vs : List Visit) (t : Table)
    (hv : visits s fuel p body = some vs) (hd : derive s fuel p body = some t)
    (v : Visit) (vm : v ∈ vs) (uid : Nat) (out : Eval)
    (hu : s.uid v.path = some uid) (he : eval s v.fuel v.path v.body = some out) :
    t.cache uid = some (out.actions.map Prod.fst) :=
  atProof s fuel p body vs t hv hd v vm uid out hu he

/-- On both sequence forms the roots of both children are visited. Their
cache entries are independent of the parent masking the right child. -/
theorem seq_children (s : Scope) (n : Nat) (p : Path) (l r : Body) (vs : List Visit)
    (ann : List Annot) (pat : Pattern Sym) (mode : CorePreexec.SeqMode)
    (ls rs : List Visit)
    (hl : visits s (n+1) (child p 0) l = some ls) (hr : visits s (n+1) (child p 1) r = some rs)
    (h : visits s (n+2) p (.mk ann (match mode with | .strong => .sseq pat l r | .weak => .wseq pat l r)) = some vs) :
    (⟨n+1,child p 0,l⟩ : Visit) ∈ vs ∧ (⟨n+1,child p 1,r⟩ : Visit) ∈ vs :=
  seqProof s n p l r vs ann pat mode ls rs hl hr h

/-- At a sequence, both actual child UID reads obtain the exact evaluated
child inventories, with no assumption about the parent's order result. -/
theorem seq_cache (s : Scope) (n : Nat) (p : Path) (l r : Body) (vs : List Visit) (t : Table)
    (ann : List Annot) (pat : Pattern Sym) (mode : CorePreexec.SeqMode)
    (body : Body) (hb : body = .mk ann (match mode with | .strong => .sseq pat l r | .weak => .wseq pat l r))
    (hv : visits s (n+2) p body = some vs) (hd : derive s (n+2) p body = some t)
    {ls rs : List Visit} {i j : Nat} {x y : Eval}
    (hl : visits s (n+1) (child p 0) l = some ls) (hr : visits s (n+1) (child p 1) r = some rs)
    (ul : s.uid (child p 0) = some i) (ur : s.uid (child p 1) = some j)
    (el : eval s (n+1) (child p 0) l = some x) (er : eval s (n+1) (child p 1) r = some y) :
    t.cache i = some (x.actions.map Prod.fst) ∧ t.cache j = some (y.actions.map Prod.fst) := by
  have m := seq_children s n p l r vs ann pat mode ls rs hl hr (hb ▸ hv)
  exact ⟨lookup_visit s _ p body vs t hv hd _ m.1 i x ul el,
    lookup_visit s _ p body vs t hv hd _ m.2 j y ur er⟩

/-- Exact order-side consumption from source witnesses for each local read.
The executable producer checks these list reconciliations at replay. -/
theorem replay_of_origins (s : Scope) (fuel : Nat) (p : Path) (body : Body) (vs : List Visit) (t : Table)
    (hv : visits s fuel p body = some vs) (hd : derive s fuel p body = some t)
    (tree : Order.Tree) (nd : tree.plan.ids.Nodup) (origins : ∀ x ∈ tree.plan.reads, ReadOrigin s vs x) :
    tree.replay t.cache = some tree.plan := by
  refine (tree.replay_iff _ _).mpr ⟨rfl,nd,?_⟩
  intro x hx; obtain ⟨v,vm,e,hu,he,eq⟩ := origins x hx
  exact (lookup_visit s fuel p body vs t hv hd v vm x.1 e hu he).trans (congrArg some eq)

/-- A derived table supplies successful evaluations and exact lookups at
all visits, including silent nodes and the unmasked sequence children. -/
theorem derived_visits (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Table)
    (hd : derive s n p body = some t) :
    ∃ vs, visits s n p body = some vs ∧ ∀ v ∈ vs, ∃ i out,
      s.uid v.path = some i ∧ eval s v.fuel v.path v.body = some out ∧ t.cache i = some (out.actions.map Prod.fst) :=
  derivedVisitProof s n p body t hd

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
