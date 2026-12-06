module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

open Core CoreAdapter

private theorem liftOrigin {s : Scope} {xs ys : List Visit} {x : Write}
    (h : ReadOrigin s xs x) (sub : xs ⊆ ys) : ReadOrigin s ys x := by
  obtain ⟨v,hv,e,hu,he,ids⟩ := h
  exact ⟨v,sub hv,e,hu,he,ids⟩

private theorem guardIds (b : Bool) (e : Eval) : (e.guard b).map Prod.fst = e.actions.map Prod.fst := by
  simp [Eval.guard, Function.comp_def]

private theorem joinOrigins {s : Scope} {vs ls rs : List Visit} {x y : Eval} {l r : Order.Tree}
    (a : Aligned s ls x l) (b : Aligned s rs y r) (sl : ls ⊆ vs) (sr : rs ⊆ vs) :
    ∀ w ∈ (Order.Tree.join l r).plan.reads, ReadOrigin s vs w := by
  intro w hw
  change w ∈ l.plan.reads ++ r.plan.reads at hw
  exact (List.mem_append.mp hw).elim (fun h => liftOrigin (a.origins w h) sl) (fun h => liftOrigin (b.origins w h) sr)

theorem rootVisit {s : Scope} {n : Nat} {p : Path} {body : Body} {vs : List Visit}
    (h : visits s n p body = some vs) : (⟨n,p,body⟩ : Visit) ∈ vs := by
  cases n with
  | zero => simp [visits] at h
  | succ n =>
    rw [visits] at h
    obtain ⟨cs, _, hs⟩ := Option.bind_eq_some_iff.mp h
    change ((cs.mapM fun (q,x) => visits s n q x).bind fun below =>
      some (below.flatten ++ [Visit.mk (n+1) p body])) = some vs at hs
    obtain ⟨below, _, eq⟩ := Option.bind_eq_some_iff.mp hs
    rw [← Option.some.inj eq]; simp

private theorem seqOrigins {s : Scope} {n : Nat} {p : Path} {l r : Body} {vs ls rs : List Visit}
    {x y : Eval} {u v : Order.Tree} {i j : Nat} {mode : CorePreexec.SeqMode}
    (a : Aligned s ls x u) (b : Aligned s rs y v) (sl : ls ⊆ vs) (sr : rs ⊆ vs)
    (ml : (⟨n,child p 0,l⟩ : Visit) ∈ ls) (mr : (⟨n,child p 1,r⟩ : Visit) ∈ rs)
    (ul : s.uid (child p 0) = some i) (ur : s.uid (child p 1) = some j)
    (el : eval s n (child p 0) l = some x) (er : eval s n (child p 1) r = some y) :
    ∀ w ∈ (Order.Tree.seq mode i j u v).plan.reads, ReadOrigin s vs w := by
  intro w hw
  change w ∈ (u.plan.reads ++ v.plan.reads) ++ [(i,u.plan.ids),(j,v.plan.ids)] at hw
  rcases List.mem_append.mp hw with h | h
  · exact joinOrigins a b sl sr w h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, sl ml, x, ul, el, a.ids⟩
    · exact ⟨_, sr mr, y, ur, er, b.ids⟩

private abbrev Step (s : Scope) (n : Nat) : Prop :=
  ∀ p b e t, eval s n p b = some e → Order.resolve s n p b = some t →
    ∃ vs, visits s n p b = some vs ∧ Aligned s vs e t

private theorem listProof (s : Scope) (n : Nat) (ih : Step s n) (cs : List (Path × Body))
    (es : List Eval) (ts : List Order.Tree)
    (he : cs.mapM (fun (p,b) => eval s n p b) = some es)
    (ht : cs.mapM (fun (p,b) => Order.resolve s n p b) = some ts) :
    ∃ logs, cs.mapM (fun (p,b) => visits s n p b) = some logs ∧
      Aligned s logs.flatten ⟨es.flatMap Eval.actions,false⟩ (ts.foldr Order.Tree.join .silent) := by
  induction cs generalizing es ts with
  | nil =>
    cases Option.some.inj he
    cases Option.some.inj ht
    exact ⟨[], rfl, ⟨rfl, by simp [Order.Tree.plan]⟩⟩
  | cons c cs rest =>
    rcases c with ⟨p,b⟩
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ht
    obtain ⟨e, he, et, het, ee⟩ := he
    obtain ⟨t, ht, tt, htt, te⟩ := ht
    cases Option.some.inj ee
    cases Option.some.inj te
    obtain ⟨xs, hx, ax⟩ := ih p b e t he ht
    obtain ⟨ys, hy, ay⟩ := rest et tt het htt
    refine ⟨xs :: ys, by simp [List.mapM_cons, hx, hy], ⟨?_, ?_⟩⟩
    · simp [Order.Tree.plan, ax.ids, show (et.flatMap Eval.actions).map Prod.fst =
        (tt.foldr Order.Tree.join .silent).plan.ids from ay.ids]
    · exact joinOrigins ax ay (List.subset_append_left ..) (List.subset_append_right ..)

private theorem unaryProof {s : Scope} {n : Nat} {p : Path} {body inner : Body} {x e : Eval} {t : Order.Tree}
    (ih : Step s n) (c : children s p body = some [(child p 0,inner)])
    (he : eval s n (child p 0) inner = some x) (ht : Order.resolve s n (child p 0) inner = some t)
    (ids : e.actions = x.actions) : ∃ vs, visits s (n+1) p body = some vs ∧ Aligned s vs e t := by
  obtain ⟨vs,hv,a⟩ := ih _ _ _ _ he ht
  refine ⟨vs ++ [⟨n+1,p,body⟩], ?_, ⟨?_,?_⟩⟩
  · rw [visits]; simp [c, List.mapM_cons, hv]
  · rw [ids]; exact a.ids
  · intro z hz; exact liftOrigin (a.origins z hz) (List.subset_append_left ..)

private theorem alignAux (s : Scope) (n : Nat) : Step s n := by
  induction n with
  | zero => intro p b e t he ht; simp [eval] at he
  | succ n ih =>
    intro p body e t he ht
    let whole := body
    rcases body with ⟨ann,node⟩
    cases node
    case pure a =>
      simp [eval] at he; simp [Order.resolve] at ht
      subst e; subst t
      exact ⟨[⟨n+1,p,_⟩], rfl, ⟨rfl, by simp [Order.Tree.plan]⟩⟩
    case action a =>
      rcases a with ⟨pol,⟨loc,tag,op⟩⟩
      cases op <;> try solve | simp [Order.resolve] at ht
      all_goals
        cases hi : s.leaf p with
        | none => simp [eval, hi] at he
        | some i =>
          simp [eval, hi] at he; simp [Order.resolve, hi] at ht
          subst e; subst t
          exact ⟨[⟨n+1,p,_⟩], rfl, ⟨rfl, by simp [Order.Tree.plan]⟩⟩
    case bound a | let_ _ _ a =>
      exact unaryProof ih rfl he ht rfl
    case save | run =>
      cases hx : s.expansion p with
      | none => simp [eval, hx] at he
      | some inner =>
        simp [eval, Order.resolve, hx] at he ht
        first
        | exact unaryProof ih (by simp [children, hx]) he ht rfl
        | obtain ⟨x, hex, eq⟩ := Option.bind_eq_some_iff.mp he
          cases Option.some.inj eq
          exact unaryProof ih (by simp [children, hx]) hex ht rfl
    case if_ c l r =>
      simp only [eval, Order.resolve, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ht
      obtain ⟨b, _, x, el, y, er, ee⟩ := he
      obtain ⟨u, tl, v, tr, te⟩ := ht
      cases Option.some.inj ee; cases Option.some.inj te
      obtain ⟨ls, hl, a⟩ := ih _ _ _ _ el tl
      obtain ⟨rs, hr, d⟩ := ih _ _ _ _ er tr
      refine ⟨ls ++ rs ++ [⟨n+1,p,whole⟩], ?_, ⟨?_,?_⟩⟩
      · rw [visits]; simp [children, List.mapM_cons, hl, hr, whole]
      · simp [Eval.branch, guardIds, Order.Tree.plan, a.ids, d.ids]
      · exact joinOrigins a d (fun _ h => by simp [h]) (fun _ h => by simp [h])
    case sseq pat l r | wseq pat l r =>
      simp only [eval, Order.resolve, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ht
      obtain ⟨x, el, y, er, ee⟩ := he
      obtain ⟨u, tl, v, tr, i, ul, j, ur, te⟩ := ht
      cases Option.some.inj ee; cases Option.some.inj te
      obtain ⟨ls, hl, a⟩ := ih _ _ _ _ el tl
      obtain ⟨rs, hr, d⟩ := ih _ _ _ _ er tr
      refine ⟨ls ++ rs ++ [⟨n+1,p,whole⟩], ?_, ⟨?_,?_⟩⟩
      · rw [visits]; simp [children, List.mapM_cons, hl, hr, whole]
      · simp [Eval.seq, guardIds, Order.Tree.plan, a.ids, d.ids]
      · exact seqOrigins a d (fun _ h => by simp [h]) (fun _ h => by simp [h])
          (rootVisit hl) (rootVisit hr) ul ur el er
    case' unseq xs | nd xs =>
      let cs := xs.zipIdx.map fun (x,i) => (child p i,x)
    case' case_ _ xs =>
      let cs := xs.zipIdx.map fun ((_,x),i) => (child p i,x)
    all_goals try solve | simp [eval] at he
    all_goals
      simp only [eval, Order.resolve, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ht
      obtain ⟨es, he, ee⟩ := he
      obtain ⟨ts, ht, te⟩ := ht
      cases Option.some.inj te
      obtain ⟨logs,hlogs,a⟩ := listProof s n ih cs es ts
        (by simpa only [cs, List.mapM_map, Function.comp_def] using he)
        (by simpa only [cs, List.mapM_map, Function.comp_def] using ht)
      refine ⟨logs.flatten ++ [⟨n+1,p,whole⟩], ?_, ⟨?_,?_⟩⟩
      · dsimp only [cs] at hlogs
        rw [visits]; simp [children, hlogs, whole]
      · first
        | cases Option.some.inj ee; exact a.ids
        | split at ee
          · rename_i silent
            cases Option.some.inj ee
            have empty : es.flatMap Eval.actions = [] := by
              apply List.flatMap_eq_nil_iff.mpr
              intro v hv
              have ok := List.all_eq_true.mp silent v hv
              simp at ok
              exact ok.1
            have ids := a.ids
            simpa [empty] using ids
          · contradiction
      · intro z hz; exact liftOrigin (a.origins z hz) (List.subset_append_left ..)

theorem alignProof (s : Scope) (n : Nat) (p : Path) (b : Body) (e : Eval) (t : Order.Tree)
    (he : eval s n p b = some e) (ht : Order.resolve s n p b = some t) :
    ∃ vs, visits s n p b = some vs ∧ Aligned s vs e t :=
  alignAux s n p b e t he ht

theorem strongVisitsProof (s : Scope) (n : Nat) (p : Path) (ann : List Annot) (pat : Pattern Sym)
    (l r : Body) (vs : List Visit) (h : visits s (n+1) p (.mk ann (.sseq pat l r)) = some vs) :
    ∃ ls rs, visits s n (child p 0) l = some ls ∧ visits s n (child p 1) r = some rs ∧
      vs = ls ++ rs ++ [⟨n+1,p,.mk ann (.sseq pat l r)⟩] := by
  rw [visits] at h
  simp [children, List.mapM_cons, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hl, rs, hr, eq⟩ := h
  exact ⟨ls,rs,hl,hr,by simpa only [List.append_assoc] using eq.symm⟩

theorem rightProof (s : Scope) (n : Nat) (p : Path) (ann : List Annot) (pat : Pattern Sym)
    (l r : Body) (vs : List Visit) (h : visits s (n+1) p (.mk ann (.sseq pat l r)) = some vs) :
    ∃ rs, visits s n (child p 1) r = some rs ∧ rs ⊆ vs := by
  obtain ⟨ls,rs,_,hr,rfl⟩ := strongVisitsProof s n p ann pat l r vs h
  exact ⟨rs,hr,fun _ hm => by simp [hm]⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
