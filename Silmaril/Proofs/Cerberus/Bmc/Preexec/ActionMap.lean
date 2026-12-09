module

public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs
public import Silmaril.Cerberus.Bmc.Preexec.Source.Defs

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap

private theorem resolveCongr (m m' : Table) (es : Edges)
    (h : ∀ a b, (a,b) ∈ es → m a = m' a ∧ m b = m' b) : resolve m es = resolve m' es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨ha,hb⟩ := h a b (by simp)
    simp only [resolve, List.mapM_cons] at ih ⊢
    rw [ha,hb,ih (fun _ _ hab => h _ _ (List.mem_cons_of_mem _ hab))]

theorem projectCongrProof (m m' : Table) (parents : Parents) (initialTid : Int)
    (actions : List Row) (po : Edges) (d : Deps)
    (h : ∀ a b, (a,b) ∈ po ++ d.addr ++ d.data ++ d.ctrl → m a = m' a ∧ m b = m' b) :
    project m parents initialTid actions po d = project m' parents initialTid actions po d := by
  unfold project
  rw [resolveCongr m m' po (fun _ _ hm => h _ _ (by simp [hm])),
    resolveCongr m m' d.addr (fun _ _ hm => h _ _ (by simp [hm])),
    resolveCongr m m' d.data (fun _ _ hm => h _ _ (by simp [hm])),
    resolveCongr m m' d.ctrl (fun _ _ hm => h _ _ (by simp [hm]))]

theorem exactProof (m : Table) (parents : Parents) (initialTid : Int) (actions : List Row)
    (rawPo : Edges) (d : Deps) (o : Projected) :
    project m parents initialTid actions rawPo d = some o ↔
    ∃ prod addr data ctrl,
      resolve m rawPo = some prod ∧ resolve m d.addr = some addr ∧
      resolve m d.data = some data ∧ resolve m d.ctrl = some ctrl ∧
      o.ordinary = actions.filter (·.tid != initialTid) ∧ o.initial = actions.filter (·.tid == initialTid) ∧
      o.po = (prod.filter fun (a,b) => a.tid == b.tid).map ids ∧
      o.asw = (prod.filter fun (a,b) => related parents a.tid b.tid).map ids ∧
      o.deps = ⟨(addr.map ids).filter o.po.contains, (data.map ids).filter o.po.contains,
        (ctrl.map ids).filter o.po.contains⟩ := by
  unfold project
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨prod,hp,addr,ha,data,hd,ctrl,hc,rfl⟩
    exact ⟨prod,addr,data,ctrl,hp,ha,hd,hc,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨prod,addr,data,ctrl,hp,ha,hd,hc,ho,hi,hpo,hs,he⟩
    refine ⟨prod,hp,addr,ha,data,hd,ctrl,hc,?_⟩
    cases o
    simp_all

theorem resolveTotalProof (m : Table) (es : Edges) :
    (∃ rs, resolve m es = some rs) ↔ ∀ a b, (a,b) ∈ es → (m a).isSome ∧ (m b).isSome := by
  induction es with
  | nil => simp [resolve]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [resolve, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ih ⊢
    constructor
    · rintro ⟨rs,e,he,rest,hr,_⟩ i j hij
      obtain ⟨x,hx,y,hy,_⟩ := he
      rcases List.mem_cons.mp hij with hij | hij
      · cases hij; simp [hx,hy]
      · exact ih.mp ⟨rest,hr⟩ i j hij
    · intro h
      obtain ⟨ha,hb⟩ := h a b (by simp)
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨rest,hr⟩ := ih.mpr fun i j hij => h i j (List.mem_cons_of_mem _ hij)
      exact ⟨(x,y)::rest,(x,y),⟨x,hx,y,hy,rfl⟩,rest,hr,rfl⟩

theorem posByRoleProof (m : Table) (prod : Edges) (thread : ActionId → Int)
    (h : ∀ a b, (a,b) ∈ prod → m a = some ⟨a,thread a⟩ ∧ m b = some ⟨b,thread b⟩) :
    resolve m prod = some (prod.map fun (a,b) => (⟨a,thread a⟩,⟨b,thread b⟩)) := by
  induction prod with
  | nil => rfl
  | cons e prod ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨ha,hb⟩ := h a b (by simp)
    simp only [resolve, Option.bind_eq_bind, Option.pure_def] at ih
    simp [resolve, ha, hb, List.mapM_cons, Option.bind_eq_bind,
      ih (fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm))]

theorem sourcePartitionOrderProof {σ : Type} (m : Table) (parents : Parents) (init : Int)
    (actions : List Row) (prod : Edges) (deps : Deps) (o : Projected) (s : SourceInput σ)
    (h : project m parents init actions prod deps = some o)
    (supply : actions.map Row.id = s.actions.map Action.id) (order : prod = s.order)
    (thread : ActionId → Int)
    (roles : ∀ a b, (a,b) ∈ prod → m a = some ⟨a,thread a⟩ ∧ m b = some ⟨b,thread b⟩)
    (initial : ∀ a ∈ actions, (a.tid == init) = (s.threadOf a.id == s.initialThread))
    (same : ∀ a b, (a,b) ∈ prod → (thread a == thread b) = (s.threadOf a == s.threadOf b)) :
    o.initial.map Row.id = s.build.initialActions.map Action.id ∧
      o.ordinary.map Row.id = s.build.actions.map Action.id ∧ o.po = s.build.po := by
  obtain ⟨rs,_,_,_,resolved,_,_,_,ordinary,ini,po,_,_⟩ := (exactProof m parents init actions prod deps o).mp h
  have rsEq := Option.some.inj (resolved.symm.trans (posByRoleProof m prod thread roles))
  subst rs
  let isInitial := fun id => s.threadOf id == s.initialThread
  have hi : actions.filter (·.tid == init) = actions.filter (isInitial ∘ Row.id) :=
    List.filter_congr fun a ha => initial a ha
  have ho : actions.filter (·.tid != init) = actions.filter ((!isInitial ·) ∘ Row.id) :=
    List.filter_congr fun a ha => congrArg (! ·) (initial a ha)
  have ht : prod.filter (fun (a,b) => thread a == thread b) =
      prod.filter (fun (a,b) => s.threadOf a == s.threadOf b) :=
    List.filter_congr fun (a,b) he => same a b he
  refine ⟨?_,?_,?_⟩
  · rw [ini,hi,← List.filter_map,supply,List.filter_map]
    rfl
  · rw [ordinary,ho,← List.filter_map,supply,List.filter_map]
    rfl
  · rw [po,List.filter_map,List.map_map]
    change (prod.filter (fun (a,b) => thread a == thread b)).map (fun (a,b) => (a,b)) = _
    rw [ht, order]
    simp [SourceInput.build]

end Silmaril.Cerberus.Bmc.Preexec.ActionMap
