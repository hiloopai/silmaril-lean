module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model
public import Silmaril.Logic.Lem.Datatype.Source.Check

/-! # Strict positivity after lexical type lookup and abbreviation expansion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core Source
open Elaboration (Key Check reject)
variable {H : Header}

abbrev Slot (H : Header) (C : Description := regular) := Σ s : Field H, C.code H s

def Code.regular : (s : Field H) → Code s
  | .atom a => .atom a
  | .member i => .member i
  | .prod a b => .prod (regular a) (regular b)
  | .list a => .list (regular a)

theorem Code.regular_type (ν : Sizes H.lengths) (s : Field H) :
    (Code.regular s).type ν = s.type ν := by
  induction s <;> simp only [Code.regular, Code.type, Field.type, *]

abbrev Classified (H : Header) (t : Template H.params H.lengths) (C : Description := regular) :=
  {f : Slot H C // ∀ ν, C.ty ν f.2 = t.erase ν}

/-- Reuse regular classification for recursive applications. An arrow
domain must be wholly external, including all arguments of old heads. -/
def classify (H : Header) (t : Template H.params H.lengths) : Option (Classified H t) :=
  if h : t.Uses H.old then some ⟨⟨_, .atom ⟨t, h⟩⟩, fun _ => rfl⟩
  else match t with
  | .arr a b =>
    if h : Template.Uses H.old a then do
      let ⟨y, hy⟩ ← classify H b
      return ⟨⟨_, .power ⟨a, h⟩ y.2⟩, fun ν => congrArg (Ty.arr (a.erase ν)) (hy ν)⟩
    else none
  | .prod a b => do
    let ⟨x, hx⟩ ← classify H a
    let ⟨y, hy⟩ ← classify H b
    return ⟨⟨_, .prod x.2 y.2⟩, fun ν => congrArg₂ Ty.prod (hx ν) (hy ν)⟩
  | .list a => do
    let ⟨x, hx⟩ ← classify H a
    return ⟨⟨_, .list x.2⟩, fun ν => congrArg Ty.list (hx ν)⟩
  | t => do
    let ⟨x, hx⟩ ← Field.classify H t
    return ⟨⟨x, Code.regular x⟩, fun ν => (Code.regular_type ν x).trans (hx ν)⟩

class Reader (C : Description) where
  read (H : Header) (t : Template H.params H.lengths) : Option (Classified H t C)

instance : Reader regular := ⟨classify⟩

variable {C : Description}

structure Branches (H : Header) (C : Description := regular) where
  body : Body H
  slot : (c : Fin body.count) → (j : Fin (body.layout c).arity) → C.code H ((body.layout c).field j)

def variant (xs : List (Surface.Name × List Surface.Ty))
    (fs : (c : Fin (names xs).length) → Fin (atName xs c).length → Slot H C) : Branches H C :=
  ⟨.variant (names xs) (fun c => ⟨_, fun j => (fs c j).1⟩), fun c j => (fs c j).2⟩

def FieldOf (E : Env) {p : Profile} (h : Aligned H p) (x : Surface.Ty) (f : Slot H C) : Prop :=
  ∃ t, Forms E p x.val (.ty t) ∧ ∀ ν, C.ty ν f.2 = (h.cast t).erase ν

inductive BodyOf (E : Env) (p : Profile) : Surface.TypeBody → Branches H C → Prop where
  | variant (h : Aligned H p) {xs fs} :
      (∀ c j, FieldOf E h ((atName xs c).get j) (fs c j)) → BodyOf E p (.variant xs) (variant xs fs)

def lowerField [Reader C] (E : Env) {p : Profile} (h : Aligned H p) (x : Surface.Ty) :
    Check {f : Slot H C // FieldOf E h x f} := do
  let ⟨t, ht⟩ ← lowerType E p x
  let some ⟨f, hf⟩ := Reader.read (C := C) H (h.cast t)
    | reject x.span "expected a supported positive field with external function domains"
  return ⟨f, t, ht, hf⟩

def body [Reader C] (E : Env) (H : Header) (d : Surface.TypeDef) :
    Check {b : Branches H C // BodyOf E (profile d.params) d.body b} := do
  let p := profile d.params
  let .isTrue ok := (inferInstance : Decidable (p.types.length = H.params ∧ p.lengths.length = H.lengths))
    | reject d.name.span "different member profiles"
  let h : Aligned H p := ⟨ok.1, ok.2⟩
  match e : d.body with
  | .variant xs =>
    let fs ← collect fun c => collect fun j => lowerField (C := C) E h ((atName xs c).get j)
    return ⟨variant xs (fun c j => (fs c j).val), e.symm ▸ BodyOf.variant h (fun c j => (fs c j).property)⟩
  | _ => reject d.name.span "expected a variant"

structure Schema (C : Description := regular) where
  header : Header
  group : Group header
  labels : Labels group C

def Schema.slots (s : Schema C) : List (List (List Scheme)) :=
  List.ofFn fun i => List.ofFn fun c => List.ofFn fun j => ⟨_, s.labels.args Adapter.anchor i c j⟩

structure Batch (path : Key) (E : Env) (ds : List Surface.TypeDef) (C : Description := regular) where
  scope : Env
  declared : DeclaresAll path E ds scope
  branches : (header path ds scope).Index → Branches (header path ds scope) C
  bodies : ∀ i, BodyOf scope (profile (original i).params) (original i).body (branches i)
  checked : (Group.mk (fun i => (branches i).body)).Checked

def Batch.schema {path E ds} (b : Batch path E ds C) : Schema C :=
  ⟨_, ⟨fun i => (b.branches i).body⟩, ⟨fun i => (b.branches i).slot⟩⟩

def elaborateWith (C : Description) [Reader C] (path : Key) (E : Env) (ds : List Surface.TypeDef) : Check (Batch path E ds C) := do
  let some first := (inductives ds).head? | reject default "expected an inductive member"
  let ⟨scope, decls⟩ ← declareAll path E ds
  let H := header path ds scope
  let bs ← collect fun (i : H.Index) => body (C := C) scope H (original i)
  let G : Group H := ⟨fun i => (bs i).val.body⟩
  let some ok := G.check? | reject first.name.span "reused head or uninhabited member"
  return ⟨scope, decls, fun i => (bs i).val, fun i => (bs i).property, ok⟩

def elaborate := elaborateWith regular

end Silmaril.Logic.Lem.Datatype.Positive.Branching
