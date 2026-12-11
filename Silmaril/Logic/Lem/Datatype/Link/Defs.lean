module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Canonical constructor and field lookup for Lem linkers -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype
open Core
open Elaboration (Key Entry)

variable {H : Header}

def Body.constructorName : (b : Body H) → Fin b.count → Option String
  | .variant ns _, c => some (ns.get c)
  | .record .., _ => none

structure Body.Record (b : Body H) where
  tag : Fin b.count
  single : ∀ c, c = tag
  label : Fin (b.layout tag).arity → String

def Body.record? : (b : Body H) → Option b.Record
  | .variant .. => none
  | .record ns _ => some ⟨(0 : Fin 1), fun c => Fin.eq_zero c, ns.get⟩

namespace Group
variable (G : Group H)

abbrev ConstructorId := Σ i : H.Index, G.Tag i

structure FieldId where
  index : H.Index
  record : (G.body index).Record
  slot : G.Slot index record.tag

def constructor? (key : Key) : Option G.ConstructorId :=
  (List.finRange H.names.length).findSome? fun i =>
    (List.finRange (G.body i).count).findSome? fun c => do
      let name ← (G.body i).constructorName c
      if H.modulePath ++ [name] = key then some ⟨i, c⟩ else none

def field? (key : Key) : Option G.FieldId :=
  (List.finRange H.names.length).findSome? fun i => do
    let r ← (G.body i).record?
    let j ← (List.finRange (G.layout i r.tag).arity).find? fun j =>
      H.modulePath ++ [r.label j] == key
    return ⟨i, r, j⟩

variable {G}

def Op.entry {ν : Sizes H.lengths} {i : H.Index} {c : G.Tag i} {a : Ty H.params}
    (o : G.Op ν i c a) : Entry G.fragment := ⟨_, .op ν i c o⟩

def constructorEntry? (G : Group H) (ν : Sizes H.lengths) (key : Key) :
    Option (Entry G.fragment) := do
  let ⟨i, c⟩ ← G.constructor? key
  return Op.entry (ν := ν) (i := i) (c := c) .ctor

def FieldId.get (f : G.FieldId) (ν : Sizes H.lengths) : Entry G.fragment :=
  Op.entry (ν := ν) (i := f.index) (c := f.record.tag) (.get f.slot)

def FieldId.set (f : G.FieldId) (ν : Sizes H.lengths) : Entry G.fragment :=
  Op.entry (ν := ν) (i := f.index) (c := f.record.tag) (.set f.slot)

/-- Record introduction is keyed by the declared type, not a fabricated value name. -/
def recordEntry? (G : Group H) (ν : Sizes H.lengths) (key : Key) :
    Option (Entry G.fragment) := do
  let i ← (List.finRange H.names.length).find? fun i => H.modulePath ++ [(H.head i).name] == key
  let r ← (G.body i).record?
  return Op.entry (ν := ν) (i := i) (c := r.tag) .ctor

inductive Operation where
  | ctor | record | get | set

def entry? (G : Group H) (ν : Sizes H.lengths) (key : Key) : Operation → Option (Entry G.fragment)
  | .ctor => G.constructorEntry? ν key
  | .record => G.recordEntry? ν key
  | .get => (G.field? key).map (·.get ν)
  | .set => (G.field? key).map (·.set ν)

end Group

/-- Recover both profiles from the nominal scrutinee, including phantom parameters. -/
structure Instance (H : Header) (i : H.Index) {n : Nat} (t : Ty n) where
  sizes : Sizes H.lengths
  args : Fin H.params → Ty n
  eq : (H.self sizes i).subst args = t

def Header.instance? (H : Header) (i : H.Index) {n : Nat} : (t : Ty n) → Option (Instance H i t)
  | .named c ns ts =>
    if e : c = H.head i then by
      subst c
      exact some ⟨ns, ts, by simp only [Ty.subst, mappedArgs_eq]⟩
    else none
  | _ => none

end Silmaril.Logic.Lem.Datatype
