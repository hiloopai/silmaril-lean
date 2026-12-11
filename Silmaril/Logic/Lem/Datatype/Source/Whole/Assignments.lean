module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Operators
public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.Development.Source.Defs

/-! # Consistency of datatype primitive tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Core Elaboration Adapter Development

variable {F : Fragment} {H : Header} {G : Group H} {heads : H.Index → TypeCtor}

/-- All keyed copies of each primitive must interpret the same typed
group operation. This also fixes copies not visible by lexical lookup. -/
def regular (G : Group H) : PrimitiveRelation F (named G) := fun M table =>
  letI := M.types
  ∃ h : G.Realizes M.types, ∀ k, table.reduct (keyed G k) = h.model

def indexed (L : Indexed.Labels G heads) : PrimitiveRelation F (Mixed.named L) := fun M table =>
  letI := M.types
  ∃ h : L.Realizes M.types, ∀ k, table.reduct (Mixed.keyed L k) = h.model

variable (M : Core.Interpretation F) (L : Indexed.Labels G heads)

theorem regular_unique (h : G.Realizes M.types) : ∃! table, regular G M table :=
  ⟨fun s z => h.model s z.2, ⟨h, fun _ => rfl⟩,
    fun _ ⟨_, eq⟩ => funext fun s => funext fun ⟨k, z⟩ => congrFun (congrFun (eq k) s) z⟩

theorem indexed_unique (h : L.Realizes M.types) : ∃! table, indexed L M table :=
  ⟨fun s z => h.model s z.2, ⟨h, fun _ => rfl⟩,
    fun _ ⟨_, eq⟩ => funext fun s => funext fun ⟨k, z⟩ => congrFun (congrFun (eq k) s) z⟩

/-- With the common basis interpreted, the entire keyed table agrees
with the installed operations, including unnamed record projections. -/
theorem regular_basis (h : G.Realizes M.types) (b : @Pattern.Includes M.types _ _ M.terms (basis M.types).reference)
    (table : @Model M.types (named G)) :
    letI := M.types
    regular G M table ↔ ∀ k, table.reduct (keyed G k) = M.terms.reduct (includeThrough b (Adapter.inclusion h)).hom := by
  let _ := M.types
  rw [(includeThrough b (Adapter.inclusion h)).agrees]
  exact ⟨fun ⟨_, ok⟩ => ok, fun ok => ⟨h, ok⟩⟩

theorem indexed_basis (h : L.Realizes M.types) (b : @Pattern.Includes M.types _ _ M.terms (basis M.types).reference)
    (table : @Model M.types (Mixed.named L)) :
    letI := M.types
    indexed L M table ↔ ∀ k, table.reduct (Mixed.keyed L k) = M.terms.reduct (includeThrough b (indexedInclusion h)).hom := by
  let _ := M.types
  rw [(includeThrough b (indexedInclusion h)).agrees]
  exact ⟨fun ⟨_, ok⟩ => ok, fun ok => ⟨h, ok⟩⟩

variable (C : Development.Contract F) (adm : M ∈ C.admitted)

include adm in
theorem regular_expansion (h : G.Realizes M.types) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (regular G))).admitted, N.reduct Hom.left = M :=
  primitives_unique C (regular G) M adm (regular_unique M h)

include adm in
theorem indexed_expansion (h : L.Realizes M.types) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (indexed L))).admitted, N.reduct Hom.left = M :=
  primitives_unique C (indexed L) M adm (indexed_unique M L h)

variable (w : World) (ks fs : List Key) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)

/-- The fresh side of the actual installed runtime satisfies the supply
relation. No interpretation of unrelated symbols is required. -/
theorem regular_runtime (h : G.Realizes w.types) :
    regular G (runtime w) ((runtime (w.install (Adapter.primitives ks G w fresh h fs))).reduct Hom.right).terms :=
  ⟨h, fun _ => rfl⟩

theorem indexed_runtime (h : L.Realizes w.types) :
    indexed L (runtime w) ((runtime (w.install (Mixed.primitives L ks fs w fresh h))).reduct Hom.right).terms :=
  ⟨h, fun _ => rfl⟩

def nested (S : Nested.Family) : PrimitiveRelation F (Nested.Link.named S) :=
  fun N table => ∃ h : S.Realizes N.types, table = Nested.Link.reference h

theorem nested_unique (S : Nested.Family) (h : S.Realizes M.types) : ∃! table, nested S M table :=
  ⟨Nested.Link.reference h, ⟨h, rfl⟩, fun _ ⟨_, e⟩ => e⟩

/-- The supply obligation selected by the actual lexical allocation. -/
def Consistent {P s ds} (a : Assigned P s ds) (M : Core.Interpretation F) : Prop :=
  match a with
  | .regular b => ∃! table, regular b.batch.group M table
  | .nested b => ∃! table, nested b.original.family M table
  | .indexed b => ∃! table, indexed b.batch.labels M table

theorem consistent {P s ds} (a : Assigned P s ds) (h : a.Meaning w.frame) : Consistent a (runtime w) := by
  cases a with
  | regular _ => exact regular_unique _ h.choose
  | nested _ => exact nested_unique _ _ h.choose
  | indexed _ => exact indexed_unique _ _ h.choose

end Silmaril.Logic.Lem.Datatype.Source.Whole
