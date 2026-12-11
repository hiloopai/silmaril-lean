module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate

/-! Admission for the existing c(k) → p(id) integer editor. Resolved
tables have no FK field. The caller must supply the complete FK list
with actions and timing for this same database. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.BoundWrites

open IntegerWrites (Store Config Op Refusal fk)
open Resolved (Schema Table Language)

variable {L : Language}

/-- Both tables in the admitted profile have one column. Each entry names
the declaring table and uses the existing FK declaration, including policy. -/
abbrev Declarations := List (String × Declaration (Fin 1))

/-- The only modeled FK is slot zero of c. Reject missing, extra,
implicit, misnamed and multi-column declarations. -/
def policy? (ds : Declarations) : Option {p : Policy // ds = [("c", explicit fk p)]} :=
  match ds with
  | [(owner, ⟨⟨i, []⟩, target, some ⟨col, []⟩, policy⟩)] =>
    if h : owner = "c" ∧ i = 0 ∧ target = "p" ∧ col = "id" then
      some ⟨policy, by simp [explicit, fk, h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
    else none
  | _ => none

def scope (s : Schema L) : Bool :=
  s.relations.tables.length == 2 && s.relations.virtuals.isEmpty &&
    s.relations.views.isEmpty && s.triggers.isEmpty &&
    s.relations.tables.all fun entry => match entry.2 with
      | .ordinary => true
      | _ => false

def integerType {m : TypingMode} : DeclaredColumnType Affinity m → Bool
  | .strict .integer => true
  | _ => false

def plain (t : Table L) (i : Fin t.width) : Bool :=
  t.checks.isEmpty && t.uniqueKeys.isEmpty && t.created.isEmpty &&
    !(t.column i).notNull && (t.column i).collation.isNone &&
    match t.source i with
    | .supplied none => true
    | _ => false

def layouts (c p : Table L) (id : Fin p.width) : Bool :=
  match c.layout, p.layout with
  | .rowid none, .alias i .ordinary => i == id
  | _, _ => false

/-- Check actual names, types and effective key metadata before using
slot zero of either stored row. Width alone establishes no correspondence. -/
abbrev Fits (b : Binding.Bound L) (k : Binding.Pair b.child b.parent) : Prop :=
  b.child.width = 1 ∧ b.parent.width = 1 ∧ b.pairs = [k] ∧
    b.child.name = "c" ∧ b.parent.name = "p" ∧ k.1.val = 0 ∧ k.2.value.val = 0 ∧
    (b.child.column k.1).name = "k" ∧ (b.parent.column k.2.value).name = "id" ∧
    integerType (b.child.column k.1).type = true ∧
    integerType (b.parent.column k.2.value).type = true ∧ k.2.collation = "binary" ∧
    plain b.child k.1 = true ∧ plain b.parent k.2.value = true ∧
    layouts b.child b.parent k.2.value = true

structure Ready (s : Schema L) (ds : Declarations) where
  policy : Policy
  declared : ds = [("c", explicit fk policy)]
  bound : Binding.Bound L
  pair : Binding.Pair bound.child bound.parent
  only : scope s = true
  selected : Binding.fromCatalog? s Store.empty.snapshot.catalog "c" 0 = some bound
  fits : Fits bound pair

def prepare? (s : Schema L) (ds : Declarations) : Option (Ready s ds) := do
  let pol ← policy? ds
  if h : scope s then
    match found : Binding.fromCatalog? s Store.empty.snapshot.catalog "c" 0 with
    | none => none
    | some b => do
      let k ← b.pairs.head?
      if fits : Fits b k then some ⟨pol.val, pol.property, b, k, h, found, fits⟩ else none
  else none

namespace Ready

variable {s : Schema L} {ds : Declarations} (r : Ready s ds)

/-- No default expression is admitted. SET DEFAULT therefore assigns NULL. -/
def config : Config := { policy := r.policy }

/-- A cached configuration can be checked but never overrides the declaration. -/
def check? (cached : Config) : Option (Ready s ds) :=
  if cached.policy.deferred == r.policy.deferred &&
      cached.policy.onDelete == r.policy.onDelete &&
      cached.policy.onUpdate == r.policy.onUpdate && cached.defaultKey.isNone then some r else none

def write (db : Connection Store) (op : Op) : Except Refusal (Connection Store) :=
  IntegerWrites.write r.config db op

/-- The singleton correspondence in Fits identifies both stored positions.
Use the bound parent type and effective collation for lookup. -/
def compare (c : IntegerWrites.Child) (p : IntegerWrites.Parent) : Option Bool :=
  r.bound.compare
    (fun x i => x.get (Fin.cast r.fits.1 i))
    (fun y i => y.get (Fin.cast r.fits.2.1 i))
    compareChild c p r.pair

end Ready

/-- Use this entry point when the caller already has an executor configuration. -/
def validate? (s : Schema L) (ds : Declarations) (cached : Config) : Option (Ready s ds) :=
  (prepare? s ds).bind (fun r => r.check? cached)

end Silmaril.SQLite.Relational.ForeignKey.BoundWrites
