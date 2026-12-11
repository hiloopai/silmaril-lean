module

public import Mathlib.Data.List.Nodup
public import Silmaril.Semantics.SQLite.Relational.Vacuum.Defs
public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Thms
public import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Thms

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Logical
open Silmaril.SQLite.Relational.Vacuum

/-- Both profiles have signed integer columns. Outer none means undefined,
inner none means SQL NULL. -/
abbrev Cell := Option (Option Int64)

inductive Layout where
  | clustered
  | implicitKey (ddl : List String) (columns : List File.LeafCatalog.Column)
  deriving DecidableEq

def Layout.columns : Layout → List File.LeafCatalog.Column
  | .clustered => [⟨"a", .integer, false, false⟩, ⟨"v", .int, false, false⟩, ⟨"b", .int, false, false⟩]
  | .implicitKey _ cs => cs

/-- Ordered declared terms. The implicit key lives outside the columns. -/
def Layout.keys : Layout → List Nat × List (String × List Nat)
  | .clustered => ([2, 0], [("ix", [1, 0])])
  | .implicitKey .. => ([], [])

structure Table where
  schema : Layout
  count : Nat
  cell : Fin count → Nat → Cell
  rowid : Fin count → Option Int

def Matches (x y : Table) (f : Fin x.count ≃ Fin y.count) : Prop :=
  x.schema = y.schema ∧ ∀ i (j : Fin x.schema.columns.length), x.cell i j = y.cell (f i) j

def Equivalent (x y : Table) : Prop := ∃ f, Matches x y f

inductive Policy where
  | fixed
  | dense

def Preserves (policy : Policy) (x y : Table) : Prop :=
  ∃ f, Matches x y f ∧ match policy with
    | .fixed => ∀ i, y.rowid (f i) = x.rowid i
    | .dense => (∃ ddl cs, x.schema = .implicitKey ddl cs) ∧
        (∀ j, (x.schema.columns.get j).rowidAlias = false) ∧
        ∀ i, (x.rowid i).isSome ∧ y.rowid (f i) = some (↑(i.val + 1) : Int)

def clustered (xs : List Schema.Clustered.Row) : Table :=
  ⟨.clustered, xs.length, fun i j =>
    let r := xs.get i
    [some r.a, r.v, some r.b][j]?, fun _ => none⟩

def integer? (encoding : File.TextEncoding) (payload : Bytes) (j : Nat) : Cell := do
  let fields ← Record.decode? encoding payload
  match ← fields[j]? with
  | .null => some none
  | .integer n => some (some n)
  | _ => none

structure Dense where
  ddl : List String
  columns : List File.LeafCatalog.Column
  encoding : File.TextEncoding
  rows : Rows

def Dense.table (d : Dense) : Table :=
  ⟨.implicitKey d.ddl d.columns, d.rows.length,
    fun i => integer? d.encoding (d.rows.get i).2, fun i => some (d.rows.get i).1.toInt⟩

abbrev Limits := BTree.Wire.Tree.Limits

def dense {b m l} {v : ResolvedPlan.Verified b m l} (s : DenseRowid.Single v) : Dense :=
  ⟨v.declarations.map Prod.fst, s.table.cols, v.db.observation.encoding, s.rows⟩

def ClusterRead (l : Limits) (b : Bytes × TwoRoot.Side) (xs : List Schema.Clustered.Row) : Prop :=
  ∃ v : TwoRoot.Certificate b.1 l b.2, v.rows = xs

def DenseRead (l : Limits) (b : Bytes) (d : Dense) : Prop :=
  ∃ (v : ResolvedPlan.Verified b [] l) (s : DenseRowid.Single v), dense s = d

def Ranked (x y : Dense) : Prop :=
  (∀ j, (x.columns.get j).rowidAlias = false) ∧
  x.ddl = y.ddl ∧ x.columns = y.columns ∧ x.encoding = y.encoding ∧ DenseRowid.Ranked x.rows y.rows

variable {B O : Type}

/-- Partial mathematical reader. Uniqueness is proved for both projections. -/
noncomputable def observe (read : B → O → Prop) (b : B) : Option O := by
  classical
  exact if h : ∃ o, read b o then some h.choose else none

def Admitted (read : B → O → Prop) (view : O → Table) (t : Table) : Prop :=
  ∃ b o, read b o ∧ view o = t

def contract (read : B → O → Prop) (view : O → Table) (p : Policy) : Contract Table where
  schemaDataEquiv := Equivalent
  implicitRowids := Preserves p
  inputWithinLimits := Admitted read view
  outputWithinLimits := Admitted read view
  outputIntegrity := Admitted read view
  outputFits := Admitted read view

def Related (read : B → O → Prop) (rel : O → O → Prop) (x y : O) : Prop :=
  (∃ b, read b x) ∧ (∃ b, read b y) ∧ rel x y

noncomputable def denote (read : B → O → Prop) (view : O → Table) (b : B) :=
  (observe read b).map view

/-- Every declared cell contains either SQL NULL or a signed integer. -/
def Total (t : Table) : Prop :=
  ∀ (i : Fin t.count) (j : Fin t.schema.columns.length), (t.cell i j).isSome = true

instance (t : Table) : Decidable (Total t) := by
  unfold Total
  infer_instance

/-- Executable projections with erased proofs tying them to the byte contract. -/
structure Checked (c : Contract Table) (d : B → Option Table) (a b : B) where
  before : Table
  after : Table
  source : d a = some before
  target : d b = some after
  accepts : c.Accepts before after
  defined : Total before ∧ Total after

end Silmaril.Formats.Sqlite.Vacuum.Logical
