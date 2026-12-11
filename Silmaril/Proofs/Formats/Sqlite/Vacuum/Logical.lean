module
public import Silmaril.Formats.Sqlite.Vacuum.Logical.Defs

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Logical.Proofs
open Silmaril.SQLite.Relational.Vacuum

theorem observed {B O : Type} {read : B → O → Prop} {b x}
    (h : read b x) (unique : ∀ y, read b y → y = x) : observe read b = some x := by
  have e : ∃ o, read b o := ⟨x, h⟩
  unfold observe
  rw [dite_eq_left e, unique _ e.choose_spec]

theorem cluster {b l side} (v : TwoRoot.Certificate b l side) :
    observe (ClusterRead l) (b, side) = some v.rows := by
  apply observed ⟨v, rfl⟩
  rintro _ ⟨w, rfl⟩
  cases v
  cases w
  grind

theorem single {b m l} {v : ResolvedPlan.Verified b m l} (s : DenseRowid.Single v) :
    DenseRead l b (dense s) ∧ observe (DenseRead l) b = some (dense s) := by
  cases s.no_metadata
  have h : DenseRead l b (dense s) := ⟨v, s, rfl⟩
  refine ⟨h, observed h ?_⟩
  rintro _ ⟨w, t, rfl⟩
  have eq : w = v := by
    cases w
    cases v
    grind
  subst w
  have eq : t = s := by
    cases t
    cases s
    grind
  rw [eq]

theorem ranked {x y : Dense} (h : Ranked x y) : Preserves .dense x.table y.table := by
  obtain ⟨plain, ddl, cols, enc, r⟩ := h
  let f := finCongr r.length_eq.symm
  refine ⟨f, ⟨by simp [Dense.table, ddl, cols], ?_⟩, ⟨_, _, rfl⟩, plain, ?_⟩
  · intro i j
    have a := r.at_rank i.val i.isLt (f i).isLt
    exact congrArg₂ (fun e b => integer? e b j.val) enc a.2.symm
  · intro i
    exact ⟨rfl, congrArg some (r.at_rank i.val i.isLt (f i).isLt).1⟩

theorem related {b m l out metadata dest} {v : ResolvedPlan.Verified b m l}
    (r : DenseRowid.Candidate v out metadata dest) :
    Related (DenseRead l) Ranked (dense r.old) (dense r.fresh) := by
  refine ⟨⟨b, (single r.old).1⟩, ⟨out, (single r.fresh).1⟩, ?_, ?_, r.columns.symm, ?_, r.ranked⟩
  · intro j
    have h := r.old.table.flags j
    simp [r.old.plain] at h
    exact h
  · exact congrArg (List.map Prod.fst) r.declarations.symm
  · have h := congrArg Observation.encoding r.observation.symm
    exact h

theorem accepts {B O : Type} {read : B → O → Prop} {view : O → Table} {p rel x y}
    (sound : ∀ a b, rel a b → Preserves p (view a) (view b))
    (h : Related read rel x y) : (contract read view p).Accepts (view x) (view y) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, r⟩ := h
  have out : Admitted read view (view y) := ⟨b, y, hb, rfl⟩
  obtain ⟨f, eq, ids⟩ := sound x y r
  exact ⟨⟨a, x, ha, rfl⟩, out, out, out, ⟨f, eq⟩, ⟨f, eq, ids⟩⟩

theorem projected {B : Type} {c : Contract Table} {d : B → Option Table} {a b x y}
    (h : TopSound c d a b) (hx : d a = some x) (hy : d b = some y) : c.Accepts x y := by
  obtain ⟨_, _, ha, hb, ok⟩ := h
  rw [hx] at ha
  rw [hy] at hb
  rwa [Option.some.inj ha, Option.some.inj hb]

end Silmaril.Formats.Sqlite.Vacuum.Logical.Proofs
