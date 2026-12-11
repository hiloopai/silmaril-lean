module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model
public import Silmaril.Logic.Lem.Datatype.Source.Check

/-! # Strict positivity after lexical type lookup and abbreviation expansion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core Source
open Elaboration (Key Check reject)
variable {H : Header}

abbrev Slot (H : Header) {P} (C : Description P := by exact regular) (u : P.Owner := by exact ()) :=
  Σ s : Field H, C.code H u s

def Code.regular : (s : Field H) → Code s
  | .atom a => .atom a
  | .member i => .member i
  | .prod a b => .prod (regular a) (regular b)
  | .list a => .list (regular a)

theorem Code.regular_type (ν : Sizes H.lengths) (s : Field H) :
    (Code.regular s).type ν = s.type ν := by
  induction s <;> simp only [Code.regular, Code.type, Field.type, *]

abbrev TypedSlot {P} (C : Description P) (H : Header) (u : P.Owner)
    (t : Template (P.localHeader H u).params (P.localHeader H u).lengths) :=
  {f : Slot H C u // ∀ ν, C.ty ν f.2 = t.erase ν}

abbrev Classified (H : Header) (t : Template H.params H.lengths) (C : Description := regular) :=
  TypedSlot C H () t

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

class Reader {P} (C : Description P) where
  read (H : Header) (u : P.Owner) (t : Template (P.localHeader H u).params (P.localHeader H u).lengths) :
    Option (TypedSlot C H u t)

instance : Reader regular := ⟨fun H _ => classify H⟩

variable {P : Profiles} {C : Description P} {u : P.Owner}

structure Branches (H : Header) {P : Profiles} (C : Description P := by exact regular)
    (u : P.Owner := by exact ()) where
  body : Body H
  slot : (c : Fin body.count) → (j : Fin (body.layout c).arity) → C.code H u ((body.layout c).field j)

def variant (xs : List (Surface.Name × List Surface.Ty))
    (fs : (c : Fin (names xs).length) → Fin (atName xs c).length → Slot H C u) : Branches H C u :=
  ⟨.variant (names xs) (fun c => ⟨_, fun j => (fs c j).1⟩), fun c j => (fs c j).2⟩

def FieldOf (E : Env) {p : Profile} (h : Aligned (P.localHeader H u) p) (x : Surface.Ty) (f : Slot H C u) : Prop :=
  ∃ t, Forms E p x.val (.ty t) ∧ ∀ ν, C.ty ν f.2 = (h.cast t).erase ν

inductive BodyOf (E : Env) (p : Profile) : Surface.TypeBody → Branches H C u → Prop where
  | variant (h : Aligned (P.localHeader H u) p) {xs fs} :
      (∀ c j, FieldOf E h ((atName xs c).get j) (fs c j)) → BodyOf E p (.variant xs) (variant xs fs)

def lowerField [Reader C] (E : Env) {p : Profile} (h : Aligned (P.localHeader H u) p) (x : Surface.Ty) :
    Check {f : Slot H C u // FieldOf E h x f} := do
  let ⟨t, ht⟩ ← lowerType E p x
  let some ⟨f, hf⟩ := Reader.read (C := C) H u (h.cast t)
    | reject x.span "expected a supported positive field with external function domains"
  return ⟨f, t, ht, hf⟩

def body [Reader C] (E : Env) (H : Header) (u : P.Owner) (d : Surface.TypeDef) :
    Check {b : Branches H C u // BodyOf E (profile d.params) d.body b} := do
  let p := profile d.params
  let .isTrue ok := (inferInstance : Decidable (p.types.length = (P.localHeader H u).params ∧ p.lengths.length = (P.localHeader H u).lengths))
    | reject d.name.span "different member profiles"
  let h : Aligned (P.localHeader H u) p := ⟨ok.1, ok.2⟩
  match e : d.body with
  | .variant xs =>
    let fs ← collect fun c => collect fun j => lowerField (C := C) E h ((atName xs c).get j)
    return ⟨variant xs (fun c j => (fs c j).val), e.symm ▸ BodyOf.variant h (fun c j => (fs c j).property)⟩
  | _ => reject d.name.span "expected a variant"

structure Schema {P : Profiles} (C : Description P := by exact regular) where
  header : Header
  group : Group header
  labels : Labels group C

def Schema.slots (s : Schema C) : List (List (List Scheme)) :=
  List.ofFn fun i => List.ofFn fun c => List.ofFn fun j => ⟨_, s.labels.argsAt i Adapter.anchor c j⟩

structure Batch (path : Key) (E : Env) (ds : List Surface.TypeDef) {P : Profiles} (C : Description P := by exact regular) where
  scope : Env
  declared : DeclaresAll path E ds scope
  branches : (i : (header path ds scope).Index) → Branches (header path ds scope) C (P.owner _ i)
  bodies : ∀ i, BodyOf scope (profile (original i).params) (original i).body (branches i)
  checked : (Group.mk (fun i => (branches i).body)).Checked
  fresh : ∀ i, P.head (header path ds scope) i ∉ scope.heads

theorem BodyOf.aligned {E p t} {bbs : Branches H C u} (h : BodyOf E p t bbs) :
    Aligned (P.localHeader H u) p := by
  cases h; assumption

/-- A supplied profile cannot change the nominal head or either arity. -/
theorem Batch.head_eq {path E ds} (b : Batch path E ds C) (i : (header path ds b.scope).Index) :
    P.head (header path ds b.scope) i = (profile (original i).params).head path (original i).name.val := by
  obtain ⟨l, r⟩ := (b.bodies i).aligned
  unfold Profile.head; rw [l, r]
  simp [Profiles.head, Profiles.site, Header.head, header, original, List.get_eq_getElem, Fin.cast]; exact List.getElem_map _

def Batch.schema {path E ds} (b : Batch path E ds C) : Schema C :=
  ⟨_, ⟨fun i => (b.branches i).body⟩, ⟨fun i => (b.branches i).slot⟩⟩

def elaborateWith (C : Description P) [Reader C] (path : Key) (E : Env) (ds : List Surface.TypeDef) : Check (Batch path E ds C) := do
  let some first := (inductives ds).head? | reject default "expected an inductive member"
  let ⟨scope, decls⟩ ← declareAll path E ds
  let H := header path ds scope
  let bs ← collect fun (i : H.Index) => body (C := C) scope H (P.owner H i) (original i)
  let G : Group H := ⟨fun i => (bs i).val.body⟩
  let some ok := G.check? | reject first.name.span "reused head or uninhabited member"
  if fresh : ∀ i, P.head H i ∉ scope.heads then
    return ⟨scope, decls, fun i => (bs i).val, fun i => (bs i).property, ok, fresh⟩
  else reject first.name.span "reused member head"

def elaborate := elaborateWith regular

end Silmaril.Logic.Lem.Datatype.Positive.Branching
