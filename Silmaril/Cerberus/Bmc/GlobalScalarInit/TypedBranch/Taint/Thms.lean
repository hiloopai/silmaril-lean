module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

open Core CoreAdapter
open Continuation (Eval)
open Continuation.ActionCache (Visit)

/-- A taint-side cache lookup identifies the ordered, unmasked IDs of an
actual child visit, provided the pre-order map binds each queried key to
its own ID. The join works inside a larger enclosing traversal. -/
theorem ids_of_visit (s : Scope) (fuel : Nat) (root : Path) (body : Body)
    (vs : List Visit) (cache : Continuation.ActionCache.Table) (v : Visit) (a : Eval) (u : Nat)
    (hv : Continuation.ActionCache.visits s.source fuel root body = some vs)
    (hd : Continuation.ActionCache.derive s.source fuel root body = some cache)
    (hm : v ∈ vs) (hu : s.source.uid v.path = some u) (hc : s.childIds = cache.cache)
    (he : Continuation.eval s.source v.fuel v.path v.body = some a)
    (keys : ∀ i ∈ a.actions.map Prod.fst, ∃ row, s.actions i = some row ∧ row.id = i) :
    s.ids v.path = some (a.actions.map Prod.fst) :=
  idsVisitProof s fuel root body vs cache v a u hv hd hm hu hc he keys

/-- Specialization to the two actual children of `Eif`. No assumption
about which arm is active, or about candidate edges, is needed. -/
theorem if_cache (s : Scope) (n : Nat) (p : Path) (a : List Annot)
    (q : TypedProfile.Pure) (l r : Body) (cache : Continuation.ActionCache.Table) (u v : Nat) (x y : Eval)
    (hd : Continuation.ActionCache.derive s.source (n+1) p (.mk a (.if_ q l r)) = some cache)
    (hc : s.childIds = cache.cache)
    (ul : s.source.uid (child p 0) = some u) (ur : s.source.uid (child p 1) = some v)
    (el : Continuation.eval s.source n (child p 0) l = some x)
    (er : Continuation.eval s.source n (child p 1) r = some y)
    (keys : ∀ i ∈ x.actions.map Prod.fst ++ y.actions.map Prod.fst,
      ∃ row, s.actions i = some row ∧ row.id = i) :
    s.ids (child p 0) = some (x.actions.map Prod.fst) ∧
      s.ids (child p 1) = some (y.actions.map Prod.fst) :=
  ifCacheProof s n p a q l r cache u v x y hd hc ul ur el er keys

/-- A scalar load installs its actual singleton taint at the named binder;
address candidates are computed from the pointer's scoped taint. -/
theorem walk_load_bind (s : Scope) (n : Nat) (p : Path) (e : Env) (a b d ty ptrAnn : List Annot)
    (loc : Loc) (ptr x : Sym) (ctype : Ctype) (mo : MemoryOrder) (pol : Polarity) (body : Body)
    (src : Nat) (addr : Atoms) (out : Output)
    (emits : s.source.leaf (child p 0) = some src) (pointer : e ptr.key = some addr)
    (h : walk s (n+1) (child p 1) (put e x [src]) body = some out) :
    let load : Body := .mk b (.action (.mk pol (.mk loc () (.load
      (.mk ty .ctype (.val (.ctype ctype))) (.mk ptrAnn (.object .pointer) (.sym ptr)) mo))))
    walk s (n+2) p e (.mk a (.sseq (.mk d (.base (some x,.loaded .integer))) load body)) =
      some ⟨out.env,out.atoms,⟨cartesian addr [src] ++ out.deps.addr, out.deps.data,out.deps.ctrl⟩⟩ :=
  loadBindProof s n p e a b d ty ptrAnn loc ptr x ctype mo pol body src addr out emits pointer h

/-- A store computes data candidates from its RHS and address candidates
from the pointer lookup after the RHS's taint effects. -/
theorem walk_store (s : Scope) (n : Nat) (p : Path) (e : Env) (a ty ptrAnn : List Annot)
    (loc : Loc) (ptr : Sym) (ctype : Ctype) (mo : MemoryOrder) (pol : Polarity) (rhs : TypedProfile.Pure)
    (lock : Bool) (dst : Nat) (addr : Atoms) (v : Value)
    (emits : s.source.leaf p = some dst) (hv : pureAt s n e rhs = some v)
    (pointer : v.env ptr.key = some addr) :
    walk s (n+1) p e (.mk a (.action (.mk pol (.mk loc () (.store lock
      (.mk ty .ctype (.val (.ctype ctype))) (.mk ptrAnn (.object .pointer) (.sym ptr)) rhs mo))))) =
        some ⟨v.env,[],⟨cartesian addr [dst],cartesian v.atoms [dst],[]⟩⟩ := by
  simp only [pureAt] at hv
  simp [walk,walkWith,emits,hv,pointer]

/-- The checked truth scaffold's negated singleton comparison retains the
atom from the compared binder, not from the integer literal. -/
theorem truth_atom (s : Scope) (n : Nat) (e : Env) (x : Sym) (k : Int) (i : Nat)
    (a b c d : List Annot) (hx : e x.key = some [i]) :
    pureAt s (n+3) e (.mk a .boolean (.not (.mk b .boolean (.op .eq
      (.mk c (.object .integer) (.sym x)) (.mk d (.object .integer) (.val (.object (.integer k)))))))) =
        some ⟨e,[i]⟩ := by
  simp [pureAt,pureWith,values,List.zipIdx_cons,List.foldlM_cons,hx,union,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

/-- Raw control candidates precede nested candidates. Both arms contribute
in static left-then-right list order to the pinned fold/cons product.
Neither candidate construction nor dependency concatenation deduplicates. -/
theorem walk_if (s : Scope) (n : Nat) (p : Path) (e : Env) (a : List Annot)
    (q : TypedProfile.Pure) (l r : Body) (v : Value) (x y : Output) (ls rs : List Nat)
    (hc : pureAt s n e q = some v) (hl : walk s n (child p 0) v.env l = some x)
    (hr : walk s n (child p 1) x.env r = some y)
    (il : s.ids (child p 0) = some ls) (ir : s.ids (child p 1) = some rs) :
    let ds := append x.deps y.deps
    walk s (n+1) p e (.mk a (.if_ q l r)) =
      some ⟨y.env,union x.atoms y.atoms,{ds with ctrl := cartesian v.atoms (ls ++ rs) ++ ds.ctrl}⟩ := by
  simp only [pureAt] at hc
  simp only [walk] at hl hr
  simp [walk,walkWith,hc,hl,hr,il,ir]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
