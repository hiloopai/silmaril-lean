module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

open Core CoreAdapter
open Continuation (Eval)
open Continuation.ActionCache (Visit)

private theorem mapKeys (m : Preexec.ActionMap.Table) (xs : List Nat)
    (h : ∀ i ∈ xs, ∃ row, m i = some row ∧ row.id = i) :
    xs.mapM (fun i => do return (← m i).id) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨r,hr,rfl⟩ := h i (by simp)
    simp only [Option.bind_eq_bind,Option.pure_def] at ih
    simp [List.mapM_cons,hr,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem idsVisitProof (s : Scope) (fuel : Nat) (root : Path) (body : Body)
    (vs : List Visit) (cache : Continuation.ActionCache.Table) (v : Visit) (a : Eval) (u : Nat)
    (hv : Continuation.ActionCache.visits s.source fuel root body = some vs)
    (hd : Continuation.ActionCache.derive s.source fuel root body = some cache)
    (hm : v ∈ vs) (hu : s.source.uid v.path = some u) (hc : s.childIds = cache.cache)
    (he : Continuation.eval s.source v.fuel v.path v.body = some a)
    (keys : ∀ i ∈ a.actions.map Prod.fst, ∃ row, s.actions i = some row ∧ row.id = i) :
    s.ids v.path = some (a.actions.map Prod.fst) := by
  have hit := Continuation.ActionCache.lookup_visit s.source fuel root body vs cache hv hd v hm u a hu he
  simpa [Scope.ids,hu,hc,hit] using mapKeys s.actions (a.actions.map Prod.fst) keys

private theorem ifChildren (s : Continuation.Scope) (n : Nat) (p : Path) (a : List Annot)
    (q : TypedProfile.Pure) (l r : Body) (vs : List Visit)
    (hv : Continuation.ActionCache.visits s (n+1) p (.mk a (.if_ q l r)) = some vs) :
    (⟨n,child p 0,l⟩ : Visit) ∈ vs ∧ (⟨n,child p 1,r⟩ : Visit) ∈ vs := by
  rw [Continuation.ActionCache.visits] at hv
  simp [Continuation.ActionCache.children,List.mapM_cons,Option.bind_eq_some_iff] at hv
  obtain ⟨ls,hl,rs,hr,rfl⟩ := hv
  have vl := Continuation.ActionCache.visits_root hl
  have vr := Continuation.ActionCache.visits_root hr
  exact ⟨by simp [vl],by simp [vr]⟩

theorem ifCacheProof (s : Scope) (n : Nat) (p : Path) (a : List Annot)
    (q : TypedProfile.Pure) (l r : Body) (cache : Continuation.ActionCache.Table) (u v : Nat) (x y : Eval)
    (hd : Continuation.ActionCache.derive s.source (n+1) p (.mk a (.if_ q l r)) = some cache)
    (hc : s.childIds = cache.cache)
    (ul : s.source.uid (child p 0) = some u) (ur : s.source.uid (child p 1) = some v)
    (el : Continuation.eval s.source n (child p 0) l = some x)
    (er : Continuation.eval s.source n (child p 1) r = some y)
    (keys : ∀ i ∈ x.actions.map Prod.fst ++ y.actions.map Prod.fst,
      ∃ row, s.actions i = some row ∧ row.id = i) :
    s.ids (child p 0) = some (x.actions.map Prod.fst) ∧
      s.ids (child p 1) = some (y.actions.map Prod.fst) := by
  obtain ⟨vs,hv,_⟩ := Continuation.ActionCache.derived_visits s.source (n+1) p _ cache hd
  obtain ⟨hl,hr⟩ := ifChildren s.source n p a q l r vs hv
  exact ⟨idsVisitProof s _ p _ vs cache _ x u hv hd hl ul hc el
    (fun i hi => keys i (List.mem_append_left _ hi)),
    idsVisitProof s _ p _ vs cache _ y v hv hd hr ur hc er
    (fun i hi => keys i (List.mem_append_right _ hi))⟩

theorem loadBindProof (s : Scope) (n : Nat) (p : Path) (e : Env) (a b d ty ptrAnn : List Annot)
    (loc : Loc) (ptr x : Sym) (ctype : Ctype) (mo : MemoryOrder) (pol : Polarity) (body : Body)
    (src : Nat) (addr : Atoms) (out : Output)
    (emits : s.source.leaf (child p 0) = some src) (pointer : e ptr.key = some addr)
    (h : walk s (n+1) (child p 1) (put e x [src]) body = some out) :
    let load : Body := .mk b (.action (.mk pol (.mk loc () (.load
      (.mk ty .ctype (.val (.ctype ctype))) (.mk ptrAnn (.object .pointer) (.sym ptr)) mo))))
    walk s (n+2) p e (.mk a (.sseq (.mk d (.base (some x,.loaded .integer))) load body)) =
      some ⟨out.env,out.atoms,⟨cartesian addr [src] ++ out.deps.addr, out.deps.data,out.deps.ctrl⟩⟩ := by
  simp only [walk] at h
  simp [walk,walkWith,emits,pointer,bind,h,append]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
