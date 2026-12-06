module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics CoreAdapter Preexec WitnessSmt RankedReplay GuardValue
open Producer Continuation
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}

private theorem storesProof (a : Ranked.Projection q slot) (u : Inputs) (unique : UniqueUIDs a u) :
    storeIds (inputs a u).tables q.body.spine [] = some (a.prefixRanks.map rankId) := by
  have hp : q.body.spine.stores.map Prod.fst = a.prefixRanks.map (fun r => (a.path r).2) := by
    rw [a.prefixPaths,← a.prefixOperands a.initValue,List.map_map]
    rfl
  have liftMap {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
      (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [List.mapM_cons,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  change q.body.spine.stores.mapM ((inputs a u).tables.leaf ∘ Prod.fst) = _
  rw [← List.mapM_map,hp,List.mapM_map]
  apply liftMap
  intro r hr
  have rt := a.prefixReader r hr
  obtain ⟨k,hk,hu⟩ := unique r rt
  have hh : a.path r = (.reader,(a.path r).2) := Prod.ext rt rfl
  have he := emitted_at a u r (a.path r).2 k hh hk hu
  simp [inputs,Tables.leaf,hk,he]

theorem initializerLookupProof (a : Ranked.Projection q slot) :
    occurrenceId a .initializer (Stage.path .create) = some 0 ∧
    occurrenceId a .initializer (Stage.path .store) = some 1 := by
  constructor
  · simp [occurrenceId]
  · have different : Stage.path .store ≠ Stage.path .create := by decide
    let good := fun r : Rank a.rows.length => a.path r == (.initializer,Stage.path .store)
    have hx : (List.finRange (a.rows.length+1)).find? good = some 0 := by
      rw [List.finRange_succ]
      simp [good,Ranked.Projection.path]
    simp [occurrenceId,different,hx,good,rankId]

private theorem foldShape (rs : List (Rank a.rows.length)) :
    let endWalk := (body a).walk
    let combined := rs.foldr (fun r tail => Fragment.seq
      ⟨[⟨rankId r,.pos,fun _ => true,"store-na"⟩],[]⟩ tail) endWalk
    combined.actions.map Action.id = rs.map rankId ++ endWalk.actions.map Action.id ∧
    combined.order = prefixPo (rs.map rankId) (endWalk.actions.map Action.id) ++ endWalk.order := by
  induction rs with
  | nil => simp [prefixPo]
  | cons r rs ih =>
    simp only [Fragment.seq,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.append_nil] at ih
    simp only [List.foldr_cons,Fragment.seq,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.append_nil,prefixPo,fan,ih.1,ih.2,List.append_assoc,and_self]

private theorem sourceProof (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) :
    let ids := [guardId a,yesId a,noId a,resultId a]
    let pref := a.prefixRanks.map rankId
    (source a l tid).order = cartesian [0,1] (pref ++ ids) ++ [(0,1)] ++
      (prefixPo pref ids ++ [(noId a,resultId a),(yesId a,resultId a),(guardId a,resultId a),
         (guardId a,noId a),(guardId a,yesId a)]) := by
  have h := foldShape (a := a) a.prefixRanks
  change (walk a).actions.map Action.id = _ ∧ (walk a).order = _ at h
  simp only [source,Projected.source,h.1,h.2]
  simp [Projected.walk,Branch.Body.walk,Branch.Body.branch,Fragment.seq,Branch.loadAction,Branch.storeAction,
    body,LocationInput.named,Projected.action,Projected.entry,Projected.aid,cartesian,List.append_assoc]

theorem sourceSupplyProof (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) :
    (source a l tid).actions.map Action.id = 0 :: 1 :: (inventory a tid).map Prod.fst := by
  have h := (foldShape (a := a) a.prefixRanks).1
  change (walk a).actions.map Action.id = _ at h
  rw [(inventory_ids a tid).1]
  simp [source,Projected.source,h,Projected.walk,Fragment.seq,Branch.Body.walk,Branch.Body.branch,
    Branch.loadAction,Branch.storeAction,body,LocationInput.named,Projected.action,Projected.entry,Projected.aid]

private theorem inventoryProof' (a : Ranked.Projection q slot) (tid : Nat) :
    let b := Ranked.taken q.body.spine a.initValue
    inventory a tid = (a.prefixRanks.map rankId).map (·,true) ++
      [(guardId a,true),(yesId a,b),(noId a,!b),(resultId a,true)] := by
  obtain ⟨hp,hg,hy,hn,hr⟩ := a.activitySplit tid
  simp only [inventory,a.staticRanks,List.map_append,List.map_cons,List.map_nil,hg,hy,hn,hr,List.map_map,Function.comp_def]
  have e : a.prefixRanks.map (fun r => (rankId r,(a.fixed tid).active r)) =
      a.prefixRanks.map (fun r => (rankId r,true)) := by
    apply List.map_congr_left
    intro r hr
    simp [hp r hr]
  rw [e]

theorem leafLookupProof (a : Ranked.Projection q slot) (u : Inputs) (unique : UniqueUIDs a u)
    (inl : Nat → Option Body) (cond : Path → TypedProfile.Pure → Option Bool)
    (r : Rank a.rows.length) (path : Path) (eq : a.path r = (.reader,path)) :
    ((inputs a u).tables.scope inl cond).leaf path = some (rankId r) := by
  obtain ⟨k,hk,hu⟩ := unique r (congrArg Prod.fst eq)
  have hu' : u.uid path = some k := by simpa [eq] using hk
  have em := emitted_at a u r path k eq hu' hu
  simp [Scope.leaf,Tables.scope,inputs,em,hu']

theorem buildAlignProof (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) (u : Inputs)
    (unique : UniqueUIDs a u) (n : Nat) (condition : Path → TypedProfile.Pure → Option Bool)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : Scoped.build q.body.spine ⟨(inputs a u).tables,(inputs a u).globalEmit,condition,
      u.underLimit,u.pureExpand⟩ _ = some o)
    (cut : Cut a o.scope n) :
    o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order := by
  rw [Scoped.build,Option.map_eq_some_iff] at h
  obtain ⟨⟨result,origin⟩,_,eq⟩ := h
  dsimp only at eq
  subst result
  obtain ⟨inl,sco⟩ := origin.registered
  have he := o.eval_eq
  have ht := o.resolve_eq
  rw [sco] at he ht
  obtain ⟨tail,tree,ids,he₀,ht₀,hs,hr,hi,hp⟩ :=
    traversal_fold q.body.spine (inputs a u).tables inl condition (n+6) [] o.evaluated o.tree he ht
  have idsEq := Option.some.inj ((storesProof a u unique).symm.trans hs)
  subst ids
  have leaf (r : Rank a.rows.length) (path : Path) (eq : a.path r = (.reader,path)) :
      o.scope.leaf path = some (rankId r) := by
    rw [sco]
    exact leafLookupProof a u unique inl condition r path eq
  obtain ⟨f,g,y,z,t,hf,hg,hy,hz,ht',hcut⟩ := cut
  obtain ⟨gp,yp,np,tp'⟩ := a.readerPaths
  have eg := Option.some.inj (hg.symm.trans (leaf _ _ gp))
  have ey := Option.some.inj (hy.symm.trans (leaf _ _ yp))
  have ez := Option.some.inj (hz.symm.trans (leaf _ _ np))
  have et := Option.some.inj (ht'.symm.trans (leaf _ _ tp'))
  subst g; subst y; subst z; subst t
  rw [← sco,List.nil_append,ReaderFrame.split_eq _ _ hf] at he₀ ht₀
  obtain ⟨ea,ti,tp⟩ := ReaderFrame.exact_frame _ _ _ _ _ _ _ _ _ hcut _ _ he₀ ht₀
  constructor
  · rw [o.readerActions,hr,inventoryProof' a tid]
    simp only [ea]
  · obtain ⟨i,j,h₁,h₂,_,_,rawEq⟩ := origin.rawInput
    have iii := initializerLookupProof a
    change occurrenceId a .initializer (Stage.path .create) = some i at h₁
    change occurrenceId a .initializer (Stage.path .store) = some j at h₂
    have e₁ := Option.some.inj (h₁.symm.trans iii.1)
    have e₂ := Option.some.inj (h₂.symm.trans iii.2)
    subst i; subst j
    rw [rawEq,sourceProof a l tid]
    simp only [readerInput,List.map_cons,List.map_nil,o.readerIds,hi,ti,o.readerPo,hp,tp]

theorem runOriginProof {l : LocationInput p} {tid : Nat} {a : Ranked.Projection q slot}
    {z : Choices (ids (preexec a l tid)).length} (g : Checked a l tid) (u : Inputs) (n : Nat)
    (o : Scoped.Result p n q.source) (h : run g z u n = some o) :
    ∃ condition, Scoped.Origin ⟨(inputs a u).tables,(inputs a u).globalEmit,condition,u.underLimit,u.pureExpand⟩ o := by
  simp only [run, Scoped.buildFromRead,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,build⟩ := h
  rw [Scoped.build,Option.map_eq_some_iff] at build
  obtain ⟨⟨res,origin⟩,_,eq⟩ := build
  change res = o at eq
  subst o
  exact ⟨_,origin⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
