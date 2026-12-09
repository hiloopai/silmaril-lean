module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

open Core CoreAdapter

private theorem lookupMem {xs : Table} (nd : (xs.map Prod.fst).Nodup) (x : Write) (h : x ∈ xs) :
    xs.lookup x.1 = some x.2 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with rfl | hi
    · exact List.lookup_cons_self
    · have ne : a.1 ≠ x.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem hi)
      simpa only [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm ne)] using ih nd.2 hi

private theorem mapM_member {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) {y : β} (hy : f x = some y) : y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, bs, hbs, e⟩ := h
    cases Option.some.inj e
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Option.some.inj (hy.symm.trans hb)]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hbs hx)

theorem atProof (s : Scope) (fuel : Nat) (p : Path) (body : Body) (vs : List Visit) (t : Table)
    (hv : visits s fuel p body = some vs) (hd : derive s fuel p body = some t)
    (v : Visit) (vm : v ∈ vs) (uid : Nat) (out : Eval)
    (hu : s.uid v.path = some uid) (he : eval s v.fuel v.path v.body = some out) :
    t.cache uid = some (out.actions.map Prod.fst) := by
  rw [derive, hv] at hd
  change ((vs.mapM (write s)).bind fun log => if (log.map Prod.fst).Nodup then some log else none) = some t at hd
  obtain ⟨bytes, hm, h⟩ := Option.bind_eq_some_iff.mp hd
  split at h
  · rename_i nd
    cases Option.some.inj h
    exact lookupMem nd (uid,out.actions.map Prod.fst) (mapM_member (write s) hm vm (by simp [write, hu, he]))
  · contradiction

theorem lastProof (s : Scope) (n : Nat) (p : Path) (body : Body) (vs : List Visit)
    (h : visits s (n+1) p body = some vs) : ∃ pre, vs = pre ++ [⟨n+1,p,body⟩] := by
  rw [visits] at h
  obtain ⟨cs, _, hs⟩ := Option.bind_eq_some_iff.mp h
  change ((cs.mapM fun (q,x) => visits s n q x).bind fun below =>
    some (below.flatten ++ [Visit.mk (n+1) p body])) = some vs at hs
  obtain ⟨below, _, eq⟩ := Option.bind_eq_some_iff.mp hs
  exact ⟨below.flatten, (Option.some.inj eq).symm⟩

theorem seqProof (s : Scope) (n : Nat) (p : Path) (l r : Body) (vs : List Visit)
    (ann : List Annot) (pat : Pattern Sym) (mode : CorePreexec.SeqMode)
    (ls rs : List Visit)
    (hl : visits s (n+1) (child p 0) l = some ls) (hr : visits s (n+1) (child p 1) r = some rs)
    (h : visits s (n+2) p (.mk ann (match mode with | .strong => .sseq pat l r | .weak => .wseq pat l r)) = some vs) :
    (⟨n+1,child p 0,l⟩ : Visit) ∈ vs ∧ (⟨n+1,child p 1,r⟩ : Visit) ∈ vs := by
  obtain ⟨lp, heq⟩ := lastProof s n _ l ls hl
  obtain ⟨rp, req⟩ := lastProof s n _ r rs hr
  cases mode <;> rw [visits] at h <;> simp [children, List.mapM_cons, hl, hr] at h <;>
    (subst vs; simp [heq, req])

private theorem mapM_at {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, bs, hbs, _⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,hb⟩
    · exact ih hbs hx

theorem derivedVisitProof (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Table)
    (hd : derive s n p body = some t) :
    ∃ vs, visits s n p body = some vs ∧ ∀ v ∈ vs, ∃ i out,
      s.uid v.path = some i ∧ eval s v.fuel v.path v.body = some out ∧ t.cache i = some (out.actions.map Prod.fst) := by
  rw [derive] at hd
  obtain ⟨vs,hv,hs⟩ := Option.bind_eq_some_iff.mp hd
  change ((vs.mapM (write s)).bind fun log => if (log.map Prod.fst).Nodup then some log else none) = some t at hs
  obtain ⟨bytes,hm,_⟩ := Option.bind_eq_some_iff.mp hs
  refine ⟨vs,hv,fun v vm => ?_⟩
  obtain ⟨w, hw⟩ := mapM_at (write s) hm vm
  rw [write] at hw
  obtain ⟨i,hu,hw⟩ := Option.bind_eq_some_iff.mp hw
  change ((eval s v.fuel v.path v.body).bind fun e => some (i,e.actions.map Prod.fst)) = some w at hw
  obtain ⟨out,he,_⟩ := Option.bind_eq_some_iff.mp hw
  exact ⟨i,out,hu,he,atProof s n p body vs t hv
    (by simp only [derive,hv]; exact hs) v vm i out hu he⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
