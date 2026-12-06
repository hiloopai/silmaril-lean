module

public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs
public import Silmaril.Cerberus.Bmc.Preexec.Source.Defs
import Silmaril.Proofs.Cerberus.Bmc.Preexec.ActionMap

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap

/-- Only map entries queried by the raw order and the three dependency
lists are needed to justify replacement of the final action map. Agreement
with the supplied action list alone does not establish this premise. -/
theorem project_congr (m m' : Table) (parents : Parents) (initialTid : Int)
    (actions : List Row) (po : Edges) (d : Deps)
    (h : ∀ a b, (a,b) ∈ po ++ d.addr ++ d.data ++ d.ctrl → m a = m' a ∧ m b = m' b) :
    project m parents initialTid actions po d = project m' parents initialTid actions po d :=
  projectCongrProof m m' parents initialTid actions po d h

/-- Exact ordered outputs of the ID/thread projection at `mk_preexec`.
The two filters of `prod` are independent: an edge can belong to both. -/
theorem project_eq_some_iff (m : Table) (parents : Parents) (initialTid : Int) (actions : List Row)
    (rawPo : Edges) (d : Deps) (o : Projected) :
    project m parents initialTid actions rawPo d = some o ↔
    ∃ prod addr data ctrl,
      resolve m rawPo = some prod ∧ resolve m d.addr = some addr ∧
      resolve m d.data = some data ∧ resolve m d.ctrl = some ctrl ∧
      o.ordinary = actions.filter (·.tid != initialTid) ∧ o.initial = actions.filter (·.tid == initialTid) ∧
      o.po = (prod.filter fun (a,b) => a.tid == b.tid).map ids ∧
      o.asw = (prod.filter fun (a,b) => related parents a.tid b.tid).map ids ∧
      o.deps = ⟨(addr.map ids).filter o.po.contains, (data.map ids).filter o.po.contains,
        (ctrl.map ids).filter o.po.contains⟩ :=
  exactProof m parents initialTid actions rawPo d o

theorem related_iff (parents : Parents) (a b : Int) :
    related parents a b = true ↔ parents a = some b ∨ parents b = some a := by
  simp [related]

/-- Precisely the endpoints in this list need entries, even when the later
thread or dependency filter would discard the edge. -/
theorem resolve_total (m : Table) (es : Edges) :
    (∃ rs, resolve m es = some rs) ↔ ∀ a b, (a,b) ∈ es → (m a).isSome ∧ (m b).isSome :=
  resolveTotalProof m es

/-- A role assignment can replace endpoint lookup only on the footprint
whose *final* bindings are known. Keys agree with row IDs in this lemma,
not in `project`. No global uniqueness or history of writes is required. -/
theorem resolve_roles (m : Table) (prod : Edges) (thread : ActionId → Int)
    (h : ∀ a b, (a,b) ∈ prod → m a = some ⟨a,thread a⟩ ∧ m b = some ⟨b,thread b⟩) :
    resolve m prod = some (prod.map fun (a,b) => (⟨a,thread a⟩,⟨b,thread b⟩)) :=
  posByRoleProof m prod thread h

/-- Compare the ordered ID partition and ordinary-`po` of two filtering
interfaces without equating their numeric thread tags. Initial tests are
compared on supplied rows; same-thread tests use *resolved* candidate
endpoints. Direction, order, and multiplicity are unchanged. -/
theorem project_source_partition_order {σ : Type} (m : Table) (parents : Parents) (init : Int)
    (actions : List Row) (prod : Edges) (deps : Deps) (o : Projected) (s : SourceInput σ)
    (h : project m parents init actions prod deps = some o)
    (supply : actions.map Row.id = s.actions.map Action.id) (order : prod = s.order)
    (thread : ActionId → Int)
    (roles : ∀ a b, (a,b) ∈ prod → m a = some ⟨a,thread a⟩ ∧ m b = some ⟨b,thread b⟩)
    (initial : ∀ a ∈ actions, (a.tid == init) = (s.threadOf a.id == s.initialThread))
    (same : ∀ a b, (a,b) ∈ prod → (thread a == thread b) = (s.threadOf a == s.threadOf b)) :
    o.initial.map Row.id = s.build.initialActions.map Action.id ∧
      o.ordinary.map Row.id = s.build.actions.map Action.id ∧ o.po = s.build.po :=
  sourcePartitionOrderProof m parents init actions prod deps o s h supply order thread roles initial same

end Silmaril.Cerberus.Bmc.Preexec.ActionMap
