module

public import Silmaril.Logic.Lem.Datatype.Source.Types.Defs
public import Silmaril.Logic.Lem.Datatype.Defs
public import Silmaril.Logic.Lem.NameRestriction.Rule

/-! # Source-to-Core correspondence for an entire type group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key)

def inductives (ds : List Surface.TypeDef) :=
  ds.filter fun d => d.body matches .variant _ | .record _

def header (path : Key) (ds : List Surface.TypeDef) (scope : Env) : Header :=
  let members := inductives ds
  let p := profile ((members.head?.map (·.params)).getD [])
  ⟨path, members.map (·.name.val), p.types.length, p.lengths.length, scope.heads⟩

def original {path : Key} {ds : List Surface.TypeDef} {scope : Env}
    (i : (header path ds scope).Index) : Surface.TypeDef :=
  (inductives ds).get (Fin.cast (List.length_map _) i)

structure Aligned (H : Header) (p : Profile) : Prop where
  types : p.types.length = H.params
  lengths : p.lengths.length = H.lengths

def Aligned.cast {H : Header} {p : Profile} (h : Aligned H p) (t : p.Ty) :
    Template H.params H.lengths := h.lengths ▸ h.types ▸ t

variable {H : Header} {p : Profile}

def FieldOf (E : Env) (h : Aligned H p) (x : Surface.Ty) (f : Field H) : Prop :=
  ∃ t, Forms E p x.val (.ty t) ∧ ∀ ν, f.type ν = (h.cast t).erase ν

def LayoutOf (E : Env) (h : Aligned H p) (xs : List Surface.Ty) (b : Layout H) : Prop :=
  ∃ e : b.arity = xs.length, ∀ j, FieldOf E h (xs.get (j.cast e)) (b.field j)

def names {α : Type} (xs : List (Surface.Name × α)) := xs.map (·.1.val)

def atName {α : Type} (xs : List (Surface.Name × α)) (i : Fin (names xs).length) : α :=
  (xs.get (i.cast (List.length_map _))).2

inductive BodyOf (E : Env) (p : Profile) : Surface.TypeBody → Body H → Prop where
  | record (h : Aligned H p) {xs fs} :
      (∀ j, FieldOf E h (atName xs j) (fs j)) → BodyOf E p (.record xs) (.record (names xs) fs)
  | variant (h : Aligned H p) {xs bs} :
      (∀ j, LayoutOf E h (atName xs j) (bs j)) →
      BodyOf E p (.variant xs) (.variant (names xs) bs)

def keys {α : Type} (path : Key) (xs : List (Surface.Name × α)) : List Key :=
  (names xs).map (fun x => path ++ [x])

/-- Nontrivial supported sections carry additional obligations when linking files.
A section belongs to a nominal head, never an abbreviation. -/
def SupportedSection (d : Surface.TypeDef) : Prop :=
  match d.nameSection with
  | none => True
  | some (label, re) => label.val = "name" ∧ (NameRestriction.rule? re).isSome ∧
      (d.body matches .abbrev _) = false

instance (d : Surface.TypeDef) : Decidable (SupportedSection d) := by
  unfold SupportedSection; split <;> infer_instance

structure Fresh (path : Key) (E : Env) (d : Surface.TypeDef) : Prop where
  name : path ++ [d.name.val] ∉ E.declared
  types : (profile d.params).types.Nodup
  lengths : (profile d.params).lengths.Nodup
  sectionOK : SupportedSection d

/-- Abbreviations see preceding declarations. Fields see all the group's names. -/
inductive Declares (path : Key) (E : Env) (d : Surface.TypeDef) : Env → Prop where
  | abbrev {x t k} : Fresh path E d → d.body = .abbrev x → Forms E (profile d.params) x.val (.ty t) →
      Frozen E (profile d.params) x.val t k →
      Declares path E d (E.bind path d.name.val ⟨profile d.params, t, k⟩)
  | opaque : Fresh path E d → d.body = .opaque →
      Declares path E d (E.external path d.name.val (profile d.params))
  | variant {xs} : Fresh path E d → d.body = .variant xs →
      (keys path xs ++ E.ctors).Nodup →
      Declares path E d { E.bind path d.name.val ((profile d.params).nominal path d.name.val) with
        ctors := keys path xs ++ E.ctors }
  | record {xs} : Fresh path E d → d.body = .record xs →
      (keys path xs ++ E.fields).Nodup →
      Declares path E d { E.bind path d.name.val ((profile d.params).nominal path d.name.val) with
        fields := keys path xs ++ E.fields }

inductive DeclaresAll (path : Key) : Env → List Surface.TypeDef → Env → Prop where
  | nil {E} : DeclaresAll path E [] E
  | cons {E F G d ds} : Declares path E d F → DeclaresAll path F ds G →
      DeclaresAll path E (d :: ds) G

structure Batch (path : Key) (E : Env) (ds : List Surface.TypeDef) where
  scope : Env
  declared : DeclaresAll path E ds scope
  group : Group (header path ds scope)
  bodies : ∀ i, BodyOf scope (profile (original i).params) (original i).body (group.body i)
  checked : group.Checked

def Batch.env {path : Key} {E : Env} {ds : List Surface.TypeDef} (b : Batch path E ds) : Env :=
  { b.scope with heads := List.ofFn (header path ds b.scope).head ++ b.scope.heads }

end Silmaril.Logic.Lem.Datatype.Source
