module

public import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Defs
public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.DenseRowid

public section
namespace Silmaril.Formats.Sqlite.Vacuum.DenseRowid

variable {xs ys zs : Rows}

theorem Ranked.length_eq (h : Ranked xs ys) : ys.length = xs.length := by
  simpa using congrArg List.length h.2.2

theorem Ranked.source_order (h : Ranked xs ys) :
    (xs.map (·.1.toInt)).Pairwise (· < ·) :=
  h.2.1.pairwise

/-- Lists have equal length. Each signed source position maps to its one-based
rank with exactly the same record bytes. The old key need not match. -/
theorem Ranked.at_rank (h : Ranked xs ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    ys[i].1.toInt = (↑(i+1) : Int) ∧ ys[i].2 = xs[i].2 := by
  have eq := List.getElem_of_eq h.2.2 (i := i) (by simpa using hy)
  simpa only [List.getElem_map, List.getElem_zipIdx, Prod.mk.injEq, Nat.add_comm 1] using eq

/-- A source lookup at a nonpositive key necessarily loses its match. -/
theorem Ranked.positive (h : Ranked xs ys) (row : Int64 × Bytes) (hr : row ∈ ys) :
    0 < row.1.toInt := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [(h.at_rank i (h.length_eq ▸ hi) hi).1]
  omega

theorem Ranked.unique (h : Ranked xs ys) (g : Ranked xs zs) : ys = zs :=
  Proofs.Formats.Sqlite.Vacuum.DenseRowid.unique h g

/-- This identity keeps the complete header obligation tied to exact replay. -/
theorem transition_iff (a b : Supported) :
    InPlace.Transition a b ↔ b.observation = a.observation ∧ Headers a.image.header b.image.header :=
  Iff.rfl

variable {source output : Bytes} {input obs : ResolvedPlan.Metadata} {limits : BTree.Wire.Tree.Limits}
variable {before : ResolvedPlan.Verified source input limits} {into? : Option String}

theorem Candidate.only_contents (c : Candidate before output obs into?) :
    c.after.db.observation = { before.db.observation with
      objects := before.db.observation.objects.map fun e =>
        { e with contents? := some (.table c.fresh.rows) } } := by
  rw [c.old.catalog]
  exact c.observation

theorem Single.no_metadata (s : Single before) : input = [] := by
  have h := before.plan.supplied
  rw [s.entries] at h
  exact List.perm_nil.mp h.symm

theorem Candidate.mode (c : Candidate before output obs into?) :
    WholePlan.modeOf c.after.db.image.header = WholePlan.modeOf before.db.image.header :=
  c.fresh.ordinary.1.trans c.old.ordinary.1.symm

theorem Candidate.exact_iff (c : Candidate before output obs into?) :
    InPlace.Transition before.db c.after.db ↔ c.fresh.rows = c.old.rows :=
  Proofs.Formats.Sqlite.Vacuum.DenseRowid.exact_iff c

/-- With the same column and decoded field, changing the implicit key cannot
change this declared-column read. This says nothing about a key lookup. -/
theorem Single.read_eq (s : Single before) (i : Fin s.table.cols.length) (a b : Int64) (v : Value) :
    (s.table.cols.get i).read? a v = (s.table.cols.get i).read? b v := by
  have h := s.table.flags i
  simp [s.plain] at h
  simp [File.LeafCatalog.Column.read?, h]

theorem reject_into (path : String) :
    replay before output obs (some path) = .error .into := by
  rfl

end Silmaril.Formats.Sqlite.Vacuum.DenseRowid
