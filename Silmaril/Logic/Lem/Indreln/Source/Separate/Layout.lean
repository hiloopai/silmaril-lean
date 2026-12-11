module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Separate.Site.Defs

/-! # Witness layouts shared across declarations in one Lem module

Only field types and indices cross the allocation pass. In particular
there are no stored clause bodies or proposed predicate implementations.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation
open Elaboration (Key Scope Check reject)

structure Member where
  name : String
  witness : String
  checker : String
  args : Telescope 0

def Member.matches (u : Member) (r : Surface.Relation) : Prop :=
  r.name.val = u.name ∧ r.witness.map (·.val) = some u.witness ∧
    r.check.map (·.val) = some u.checker ∧ r.functions = []

instance (u : Member) (r : Surface.Relation) : Decidable (u.matches r) := by
  unfold Member.matches; infer_instance

structure Family where
  path : Key
  members : List Member
  slots : List (String × Constructor 0 members.length)

/-- To allow adapted operands, prove that the ordinary-expression name
ban covers every path to an earlier witnessed predicate. An alias or a
qualified exposure outside that ban retains the original key ban. -/
def covered (keys : List Key) : Nat → Elaboration.Namespace → List String → Bool
  | 0, _, _ => false
  | n+1, ns, ban =>
    ns.values.all (fun (x,k) => !keys.contains k || ban.contains x) &&
    ns.modules.all (fun (_, child) => covered keys n child [])

namespace Family
variable (f : Family)

abbrev Id := Fin f.members.length
abbrev member (i : f.Id) := f.members.get i
abbrev sig : Signature 0 f.members.length := fun i => (f.member i).args
abbrev shape : Shape 0 f.members.length := ⟨f.slots.length, fun k => (f.slots.get k).2⟩
abbrev wit (i : f.Id) : Ty 0 := Adapter.named f.path (f.member i).witness
abbrev chk (i : f.Id) : Ty 0 := (f.wit i).arr (Adapter.maybeTy (Adapter.bundleTy (f.sig i).types))

def layouts? : Option Adapter.Layouts :=
  Adapter.register f.shape fun i => some (Adapter.nullary f.path (f.member i).witness)

@[instance_reducible] def equalArgs {T} (Q : Adapter.Full T) (i : f.Id) : DecidableEq (Args T f.sig Fin.elim0 i) :=
  match argumentEq (fun _ : Fin 1 => f.sig i) with
  | some eqs => eqs T Fin.elim0 0
  | none => Q.eqArgs f.sig T Fin.elim0 i

structure Codec (T : TypeModel) where
  value : ∀ i, f.shape.value T Fin.elim0 i ≃ @Val 0 T Fin.elim0 (f.wit i)
  results : Adapter.Results T
  eqs : EqualArgs T f.sig Fin.elim0

/-- A faster decision procedure cannot change this model. -/
theorem Codec.with_eqs {T} (C : f.Codec T) (eqs : EqualArgs T f.sig Fin.elim0) :
    {C with eqs} = C := by rw [Subsingleton.elim eqs C.eqs]

def codec? {T} (a : Mapped.Supply T) : Option (f.Codec T) :=
  let pick i := a.layouts.carrierOver f.path (f.member i).witness a.realizes i f.shape
  if h : ∀ i, (pick i).isSome then
    some ⟨fun i => (pick i).get (h i) Fin.elim0, a.results, f.equalArgs a.predicates⟩
  else none

/-- Only the current members and already published relations are
candidates. Unused future names cannot capture local variables. -/
def ctx (w : Elaboration.World) (s : Scope) (rs : List Surface.Relation) : Context w [] f.sig :=
  let E := Adapter.environment s
  let current := rs.map (·.name.val)
  let names i :=
    let x := (f.member i).name
    if current.contains x || E.witnessed.contains (s.key x) then x else ""
  let safe := covered E.witnessed 256 s.visible (List.ofFn names)
  { visible := s.visible, names, noModes := true
    blocked := if safe then E.relations.filter (!E.witnessed.contains ·) else E.relations
    guardBlocked := if safe then [] else E.witnessed }

end Family

structure Outline where
  members : List Member := []
  slots : List (String × String × List (Ty 0) × List String) := []
  other : Adapter.Layouts := []

def observe (target : Surface.Target) (path : Key) (hints : Surface.Rule → Option Surface.Ty)
    (P : Datatype.Adapter.Prepared) (s : Scope) (d : Surface.Decl) (o : Outline) : Check Outline := do
  let .relations ts rs cs := d.val | return o
  unless Elaboration.selected target ts && generates rs do return o
  unless s.path == path do
    return {o with other := ← Adapter.Layouts.collect target P s d o.other}
  let ms ← rs.mapM fun r => do
    let some u := r.witness | reject r.name.span "separate mode requires a witness"
    let some v := r.check | reject r.name.span "separate mode requires a checker"
    let a ← linkHeader (Adapter.environment s) 256 [] r
    return Member.mk r.name.val u.val v.val a.val
  let names := (o.members ++ ms).map (·.name)
  let slots ← cs.mapM fun r => do
    let fields ← Mapped.hintTypes s hints r
    let children ← Adapter.subgoals names.get 256 r.premise
    return (r.name.val, r.relation.val, fields, children.map fun a => names.get a.1)
  return {o with members := o.members ++ ms, slots := o.slots ++ slots}

def Outline.family (o : Outline) (path : Key) : Check Family := do
  let find (x : String) := do
    let some i := (List.finRange o.members.length).find? (fun j => (o.members.get j).name == x)
      | reject default ("unknown witness member " ++ x)
    return i
  let slots ← o.slots.mapM fun (name, head, fields, deps) => do
    let i ← find head
    let ids ← deps.mapM find
    return (name, Constructor.mk i ⟨fields.length, fields.get⟩ ids.length ids.get)
  return ⟨path, o.members, slots⟩

end Silmaril.Logic.Lem.Indreln.Source.Separate
