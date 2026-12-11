module

public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Groups.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Paths
public import Silmaril.Logic.Lem.Datatype.Shape.Thms
public import Silmaril.Logic.Lem.Datatype.Nested.Model
public import Silmaril.Logic.Lem.Datatype.Indexed.Schema
public import Silmaril.Logic.Lem.Datatype.Indexed.Operators
public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Datatype carriers prepared before file linking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- A schema fixes the entire recursive family, including field order. -/
structure Schema where
  header : Header
  group : Group header

private local instance {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Schema
deriving instance DecidableEq for Indexed.Schema
deriving instance DecidableEq for Interpretation

/-- Decide the same schema equality without reducing dependent casts
by extensional equality of finite field-indexing functions. -/
def Schema.layoutEq (a b : Datatype.Adapter.Schema) : Decidable (a = b) :=
  if h : a.header = b.header then
    if g : Shape.shape (h ▸ a.group : Datatype.Group b.header) = Shape.shape b.group then
      .isTrue (by cases a; cases b; cases h; exact congrArg (Datatype.Adapter.Schema.mk _) (Shape.shape_injective g))
    else .isFalse fun eq => by subst b; exact g rfl
  else .isFalse fun eq => h (congrArg _ eq)

def schema {path E ds} (b : Source.Batch path E ds) : Schema := ⟨_, b.group⟩

def Schema.protectedHeads (g : Schema) := List.ofFn g.header.head ++ g.header.old

/-- The environment remembers already allocated names. Visibility is
recomputed from the lexical scope each time a group is checked. -/
structure Family where
  first : Key
  before : Source.Env
  schema : Schema

/-- Only the nominal head is needed by this closed iteration algebra.
The original scope and spellings are checked again at publication. -/
structure Iterated where
  before : Source.Env
  family : Nested.Family
  names : Fin family.layout.count → String

def Iterated.first (g : Iterated) : Key := g.family.path ++ [g.family.name]

structure Prepared where
  types : TypeModel
  builtins : List TypeCtor
  ledger : Source.Env
  families : List Family
  realizes : ∀ g ∈ families, g.schema.group.Realizes types
  covers : ∀ g ∈ families, g.schema.protectedHeads ⊆ ledger.heads
  indexed : List Indexed.Family
  realizesIndexed : ∀ g ∈ indexed, g.schema.labels.Realizes types
  coversIndexed : ∀ g ∈ indexed, g.schema.protectedHeads ⊆ ledger.heads
  nested : List Iterated
  realizesNested : ∀ g ∈ nested, g.family.Realizes types
  coversNested : ∀ g ∈ nested, g.family.head ∈ ledger.heads

def Prepared.empty (I : TypeModel) (E : Source.Env := .initial)
    (builtins : List TypeCtor := scalarTypes) : Prepared :=
  ⟨I, builtins, E, [], by simp, by simp, [], by simp, by simp, [], by simp, by simp⟩

/-- Clients can add new interpretations before startup, provided all
previously protected interpretations stay the same. -/
def Prepared.rebase (P : Prepared) (D : TypeModel) (same : Agrees P.ledger.heads D P.types) : Prepared :=
  { P with
    types := D
    realizes := fun g mem =>
      (P.realizes g mem).congr (fun c hc => same c (P.covers g mem (List.mem_append_right _ hc)))
        (fun i => same _ (P.covers g mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
    realizesNested := fun g mem => (same _ (P.coversNested g mem)).trans (P.realizesNested g mem)
    realizesIndexed := fun g mem =>
      (P.realizesIndexed g mem).congr (fun c hc => same c (P.coversIndexed g mem (List.mem_append_right _ hc)))
        (fun i => same _ (P.coversIndexed g mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))) }

/-- Only realized regular groups supply positive wrappers. A spelling
or a foreign type interpretation alone never licenses recursion. -/
def Prepared.wrapper? (P : Prepared) (c : TypeCtor) :
    Option {w : Positive.Wrapper // w.head = c ∧ w.Realizes P.types} :=
  P.families.attach.findSome? fun f =>
    let g := f.val.schema
    (List.finRange g.header.names.length).findSome? fun i =>
      if e : g.header.head i = c then
        if one : g.header.params = 1 then
          if slots : Positive.Polynomial.Slots g.group then
            if seed : (g.group.pool g.header.names.length i).isSome then
              some ⟨⟨_, g.group, i, one, slots, seed⟩, e, fun ν δ => P.realizes _ f.property ν δ i⟩
            else none
          else none
        else none
      else none

def Prepared.prior (P : Prepared) : Indexed.Prior := fun c =>
  (P.wrapper? c).map fun w => ⟨w.val, w.property.1⟩

theorem Prepared.realizesPrior (P : Prepared) : P.prior.Realizes P.types := by
  intro c w e
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact v.property.2

def Prepared.elaborateIndexed (P : Prepared) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) :=
  Indexed.elaborateUsing P.prior path E ds

/-- Re-establish realization in a rebuilt carrier table (for example,
after an abstract type has been assigned a source representation). -/
def Prepared.readyLabel? (P : Prepared) {H : Header} {heads : H.Index → TypeCtor} {p : TypeCtor} :
    {s : Field H} → (a : Indexed.Label heads p s) → Option (PLift (a.Ready P.types))
  | _, .atom _ | _, .child .. => some ⟨trivial⟩
  | _, .prod x y => do
    let a ← P.readyLabel? x
    let b ← P.readyLabel? y
    return ⟨a.down, b.down⟩
  | _, .list x | _, .power _ x => P.readyLabel? x
  | _, .wrap w _ _ x => do
    let v ← P.wrapper? w.head
    if e : v.val = w then
      let a ← P.readyLabel? x
      return ⟨e ▸ v.property.2, a.down⟩
    else none

def Prepared.ready? (P : Prepared) (g : Indexed.Schema) : Option (PLift (g.labels.Ready P.types)) :=
  let valid := fun i c j => P.readyLabel? (g.labels.slot i c j)
  if ok : ∀ i c j, (valid i c j).isSome then some ⟨fun i c j => ((valid i c j).get (ok i c j)).down⟩
  else none

/-- The realization witness is propositional. The whole schema determines
which group the operator belongs to. -/
abbrev Primitive (D : TypeModel) (s : Scheme) :=
  Σ g : {g : Schema // g.group.Realizes D}, g.val.group.Sym s

theorem Primitive.ext {D : TypeModel} {s : Scheme} {x y : Primitive D s}
    (h : x.1 = y.1) (e : x.2.code = y.2.code) : x = y := by
  rcases x with ⟨g, x⟩; rcases y with ⟨k, y⟩; cases h
  cases Group.Sym.code_inj e; rfl

/-- Compare the codes without transporting a symbol along an extensional
equality of field layouts before reading its tag or slot. -/
def Primitive.decEq {D : TypeModel} (s : Scheme) : DecidableEq (Primitive D s) := fun x y =>
  if h : x.2.code = y.2.code then
    letI : DecidableEq Schema := Schema.layoutEq
    decidable_of_iff (x.1.val = y.1.val) ⟨fun e => Primitive.ext (Subtype.ext e) h, by rintro rfl; rfl⟩
  else .isFalse fun eq => by subst y; exact h rfl

abbrev IndexedPrimitive (D : TypeModel) (s : Scheme) :=
  Σ g : {g : Indexed.Schema // g.labels.Realizes D}, g.val.labels.Sym s

theorem IndexedPrimitive.ext {D : TypeModel} {s : Scheme} {x y : IndexedPrimitive D s}
    (h : x.1 = y.1) (e : x.2.code = y.2.code) : x = y := by
  rcases x with ⟨g, x⟩; rcases y with ⟨k, y⟩; cases h
  cases eq_of_heq (x.code_inj y rfl e); rfl

def IndexedPrimitive.decEq {D : TypeModel} (s : Scheme) : DecidableEq (IndexedPrimitive D s) := fun x y =>
  decidable_of_iff (x.1.val = y.1.val ∧ x.2.code = y.2.code)
    ⟨fun h => IndexedPrimitive.ext (Subtype.ext h.1) h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

def primitiveDecEq {D : TypeModel} (s : Scheme) : DecidableEq (Primitive D s ⊕ IndexedPrimitive D s) :=
  letI := Primitive.decEq (D := D) s
  letI := IndexedPrimitive.decEq (D := D) s
  fun
    | .inl x, .inl y => decidable_of_iff (x = y) ⟨congrArg Sum.inl, Sum.inl.inj⟩
    | .inr x, .inr y => decidable_of_iff (x = y) ⟨congrArg Sum.inr, Sum.inr.inj⟩
    | .inl _, .inr _ | .inr _, .inl _ => .isFalse (by intro h; cases h)

/-- Every operation lives in the common basis, including all size instances
and the unnamed pattern destructors. Its use still requires lexical resolution. -/
def basis (D : TypeModel) : Basis D where
  frag := ⟨fun s => Primitive D s ⊕ IndexedPrimitive D s⟩
  symbolEq := .ofDecidable primitiveDecEq
  reference s
    | .inl c => c.1.property.model s c.2
    | .inr c => c.1.property.model s c.2

def inclusion {D : TypeModel} {H : Header} {G : Group H} (h : G.Realizes D) :
    Pattern.Includes (basis D).reference h.model :=
  ⟨fun _ c => .inl ⟨⟨⟨H, G⟩, h⟩, c⟩, rfl⟩

def indexedInclusion {D : TypeModel} {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
    {L : Indexed.Labels G heads} (h : L.Realizes D) :
    Pattern.Includes (basis D).reference h.model :=
  ⟨fun _ c => .inr ⟨⟨⟨H, G, heads, L⟩, h⟩, c⟩, rfl⟩

abbrev fieldNames := Namespace.fieldNames

def constructorNames (ds : List Surface.TypeDef) : List String :=
  ds.flatMap fun d => match d.body with | .variant xs => Source.names xs | _ => []

abbrev localField := Namespace.localField
abbrev fieldAt := Namespace.fieldAt

def ctorKey (ns : Namespace) (p : Surface.Path) := ns.constructorAt (components p)

end Silmaril.Logic.Lem.Datatype.Adapter
