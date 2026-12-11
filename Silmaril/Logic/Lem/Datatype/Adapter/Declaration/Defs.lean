module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Indexed
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Nested
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Family

/-! # Independent obligations at a datatype declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- Lexical formation and the allocation agree on the *whole* schema. -/
structure Allocation (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) where
  family : Family
  allocated : family ∈ P.families
  batch : Source.Batch s.path (environment family.before s.visible ds) ds
  same : schema batch = family.schema
  bindings : Matches P.ledger batch

variable {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}

theorem Allocation.realizes (a : Allocation P s ds) : a.batch.group.Realizes P.types := by
  change (schema a.batch).group.Realizes P.types
  rw [a.same]; exact P.realizes _ a.allocated

variable {H : Header} {G : Group H}

def scheme (G : Group H) (i : H.Index) (c : G.Tag i) : Scheme :=
  ⟨H.params, G.ctorTy anchor i c⟩

/-- The actual lookup and runtime of *every* source constructor must give
the tagged injection, on all type assignments and all ordered fields. -/
def Exposes (v : Frame) (h : G.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  letI := v.types
  ∃ z : v.frag.Const (scheme G i c), v.lookup (H.modulePath ++ [x]) = some ⟨_, z⟩ ∧
    ∀ δ xs, Curried.uncurry δ _ _ (v.runtime _ z δ) xs = h.make anchor δ i c xs

/-- At a sized constructor the actual file namespace must provide the
whole scheme through a model-preserving inclusion. -/
def ExposesFamily (v : Frame) (h : G.Realizes v.types) (i : H.Index) (c : G.Tag i)
    (x : String) : Prop :=
  letI := v.types
  ∃ f : @Pattern.Includes v.types _ _ v.runtime h.model,
    v.familyAt (H.modulePath ++ [x]) = some ((G.ctorFamily i c).map f.hom)

/-- The header, not the caller, determines the required lookup channel. -/
def Exports (v : Frame) (h : G.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  if H.lengths = 0 then Exposes v h i c x else ExposesFamily v h i c x

/-- The lexical part of either elaboration, including aliases and opaque heads. -/
structure Lexical (s : Scope) (ds : List Surface.TypeDef) where
  before : Source.Env
  scope : Source.Env
  declared : Source.DeclaresAll s.path (environment before s.visible ds) ds scope

inductive Assigned (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) where
  | regular (a : Allocation P s ds)
  | indexed (a : IndexedAllocation P s ds)
  | nested (a : NestedAllocation P s ds)

def Assigned.batch : Assigned P s ds → Lexical s ds
  | .regular a => ⟨a.family.before, a.batch.scope, a.batch.declared⟩
  | .indexed a => ⟨a.family.before, a.batch.scope, a.batch.declared⟩
  | .nested a => ⟨a.family.before, a.original.scope, by
      have h := a.original.declared
      exact Eq.mp (congrArg (fun ds => Source.DeclaresAll s.path
        (environment a.family.before s.visible ds) ds a.original.scope) a.one.symm) h⟩

def Assigned.pub : Assigned P s ds → Publication
  | .regular a => publication a.batch
  | .indexed a => indexedPublication a.batch
  | .nested a => typePublication s.path a.original.scope ds (constructorNames ds) []

def Assigned.Meaning (v : Frame) : Assigned P s ds → Prop
  | .regular a => ∃ h : a.batch.group.Realizes v.types,
      ∀ i c x, (a.batch.group.body i).constructorName c = some x → Exports v h i c x
  | .indexed a => ∃ h : a.batch.labels.Realizes v.types,
      ∀ i c x, (a.batch.group.body i).constructorName c = some x → Mixed.Exports v h i c x
  | .nested a => Nested.Link.Exposes v a.original

def Declaration (P : Prepared) (w : Frame) (s : Scope) (d : Surface.Decl)
    (pub : Publication) (v : Frame) : Prop :=
  w.types = P.types ∧ v.types = w.types ∧
  ∃ ds, d.val = .types ds ∧ ∃ a : Assigned P s ds, pub = a.pub ∧ a.Meaning v

/-- For this type group, a shared policy must imply the datatype
rule on both channels. Other jobs may use completely different rules. -/
def Governed (P : Prepared) (r : Rules) (ds : List Surface.TypeDef) : Prop :=
  ∀ w s span p v,
    (r.declaration w s ⟨span, .types ds⟩ p v ∨ ∃ cs, r.declarationStep w s ⟨span, .types ds⟩ p v cs) →
      Declaration P w s ⟨span, .types ds⟩ p v

/-- A checked allocation in the lexical block and the advertised meanings
of every constructor in the final runtime. -/
def Declared (P : Prepared) (v : World) (path : Key) (ds : List Surface.TypeDef) : Prop :=
  ∃ s, s.path = path ∧ ∃ a : Assigned P s ds, a.pub.valid s ∧ a.Meaning v.frame

/-- Distinct exported identities also stay distinct as Core symbols. -/
def named (G : Group H) : Fragment := ⟨fun t => Key × G.Sym t⟩

def names (ks : List Key) (G : Group H) (k : Key) : Option (Entry (named G)) :=
  if k ∈ ks then (G.constructor? k).map fun id =>
    ⟨scheme G id.1 id.2, k, .op anchor id.1 id.2 .ctor⟩
  else none

def Presents (ks : List Key) (G : Group H) (i : H.Index) (c : G.Tag i) : Prop :=
  match (G.body i).constructorName c with
  | none => True
  | some x => H.modulePath ++ [x] ∈ ks ∧ G.constructor? (H.modulePath ++ [x]) = some ⟨i, c⟩

instance (ks : List Key) (G : Group H) (i : H.Index) (c : G.Tag i) :
    Decidable (Presents ks G i c) := by unfold Presents; split <;> infer_instance

end Silmaril.Logic.Lem.Datatype.Adapter
