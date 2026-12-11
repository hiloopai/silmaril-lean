module
public import Silmaril.Formats.Sqlite.Vacuum.Logical.Defs
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Logical

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Logical
open Silmaril.SQLite.Relational.Vacuum

noncomputable def bridge {B O : Type} (read : B → O → Prop) (view : O → Table)
    (p : Policy) (rel : O → O → Prop)
    (sound : ∀ x y, rel x y → Preserves p (view x) (view y)) :
    ObservationBridge (contract read view p) (denote read view) (observe read) (Related read rel) where
  decode := view
  denotation := by intro b o h; simp [denote, h]
  soundObservation := fun {_ _} h => Proofs.accepts sound h

theorem fixed (x : Table) : Preserves .fixed x x :=
  ⟨Equiv.refl _, ⟨rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem ranked {x y : Dense} (h : Ranked x y) : Preserves .dense x.table y.table :=
  Proofs.ranked h

noncomputable def clusterBridge (l : Limits) :=
  bridge (ClusterRead l) clustered .fixed Eq (fun x _ h => h ▸ fixed (clustered x))

noncomputable def denseBridge (l : Limits) :=
  bridge (DenseRead l) Dense.table .dense Ranked (fun _ _ h => ranked h)

theorem keyInjective {b l side} (v : TwoRoot.Certificate b l side) :
    Function.Injective (v.rows.map Schema.Clustered.Row.key).get :=
  List.Nodup.injective_get v.keys.2

theorem clusterObserved {b l side} (v : TwoRoot.Certificate b l side) :
    observe (ClusterRead l) (b, side) = some v.rows := Proofs.cluster v

theorem denseObserved {b m l} {v : ResolvedPlan.Verified b m l} (s : DenseRowid.Single v) :
    observe (DenseRead l) b = some (dense s) := (Proofs.single s).2

theorem clusterReplay {b l out dest} {v : TwoRoot.Certificate b l .source}
    (r : TwoRoot.Replay v out dest) :
    TopSound (contract (ClusterRead l) clustered .fixed) (denote (ClusterRead l) clustered)
      (b, .source) (out, .target) :=
  ⟨_, _, (clusterBridge l).denotation (clusterObserved v),
    (clusterBridge l).denotation (clusterObserved r.after),
    (clusterBridge l).soundObservation ⟨⟨(b, .source), v, rfl⟩, ⟨(out, .target), r.after, rfl⟩, r.declared.symm⟩⟩

theorem denseReplay {b m l out metadata dest} {v : ResolvedPlan.Verified b m l}
    (r : DenseRowid.Candidate v out metadata dest) :
    TopSound (contract (DenseRead l) Dense.table .dense) (denote (DenseRead l) Dense.table) b out :=
  ⟨_, _, (denseBridge l).denotation (denseObserved r.old),
    (denseBridge l).denotation (denseObserved r.fresh),
    (denseBridge l).soundObservation (Proofs.related r)⟩

theorem clusteredTotal (xs : List Schema.Clustered.Row) : Total (clustered xs) := by
  intro i j
  have h : j.val < 3 := j.isLt
  simp [clustered, h]

def checkedCluster {b l out dest} {v : TwoRoot.Certificate b l .source}
    (r : TwoRoot.Replay v out dest) :
    Checked (contract (ClusterRead l) clustered .fixed) (denote (ClusterRead l) clustered)
      (b, .source) (out, .target) :=
  let hx := (clusterBridge l).denotation (clusterObserved v)
  let hy := (clusterBridge l).denotation (clusterObserved r.after)
  ⟨clustered v.rows, clustered r.after.rows, hx, hy,
    Proofs.projected (clusterReplay r) hx hy, clusteredTotal _, clusteredTotal _⟩

def checkedDense? {b m l out metadata dest} {v : ResolvedPlan.Verified b m l}
    (r : DenseRowid.Candidate v out metadata dest) :
    Option (Checked (contract (DenseRead l) Dense.table .dense) (denote (DenseRead l) Dense.table) b out) :=
  let x := (dense r.old).table
  let y := (dense r.fresh).table
  if h : Total x ∧ Total y then
    let hx := (denseBridge l).denotation (denseObserved r.old)
    let hy := (denseBridge l).denotation (denseObserved r.fresh)
    some ⟨x, y, hx, hy, Proofs.projected (denseReplay r) hx hy, h⟩
  else none

end Silmaril.Formats.Sqlite.Vacuum.Logical
