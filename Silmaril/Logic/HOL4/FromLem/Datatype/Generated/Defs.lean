module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Thms
public import Silmaril.Logic.HOL4.FromLem.Mapping.Directives

@[expose] public section

/-! # Fresh HOL4 variant declarations

The arity table reserves the type slots. The caller supplies the previous
type inventory and proposed qualified spellings. Constant freshness is
checked against the signature itself. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated

open Lem
open Lem.Datatype (Header Group Sizes)
open Mapping (Plan Route)
variable {O : TypeOps} {H : Header}

/-- Explicit renames are binding. An active type representation cannot
authorize a fresh declaration. -/
def localType (thy : String) (us : List Directives.Update) (key : Elaboration.Key) (q : QName) : Bool :=
  match Directives.collect .hol ⟨.ty, key⟩ us with
  | .error _ => false
  | .ok slot => Mapping.allowed q && q.thy == thy && slot.obligations.typeRep.isNone &&
      slot.obligations.sorts.isNone && slot.presentation.renamed.getD q.name == q.name

def localCtor (thy : String) (us : List Directives.Update) (r : Route) : Bool :=
  r.target.thy == thy && match Mapping.request thy us r.source with
    | some ⟨none, _⟩ => r.origin == .generated
    | some ⟨some x, _⟩ => r.origin == .renamed && r == x
    | none => false

variable (G : Group H) (ν : Sizes H.lengths) (B : Library O)

def slots := List.ofFn fun i : H.Index => B.name ⟨H.head i, ν⟩

def Local (thy : String) (us : List Directives.Update) (old : List QName)
    (p : Plan) (S : Signature O) : Prop :=
  (slots ν B).Nodup ∧
    (∀ i, B.name ⟨H.head i, ν⟩ ∉ old ∧
      localType thy us (H.modulePath ++ [(H.head i).name]) (B.name ⟨H.head i, ν⟩)) ∧
    ∀ r ∈ p.val, localCtor thy us r ∧ S.lookup r.target = none

instance (thy us old p S) : Decidable (Local (H := H) ν B thy us old p S) := by
  unfold Local; infer_instance

/-- Each accepted route installs exactly its resolved constructor scheme. -/
def declare (S : Signature O) : List Route → Option {U // S ≤ U}
  | [] => some ⟨S, le_refl _⟩
  | r :: rs => do
    let ⟨i, c⟩ ← G.constructor? r.source
    let f ← FreshName.check S r.target
    if covers : ∀ j, j ∈ (ty B (G.ctorTy ν i c)).vars then
      let s := scheme B (ctorScheme G ν i c) covers
      let result ← declare (f.declare s) rs
      return ⟨result.val, le_trans (f.inclusion s) result.property⟩
    else none

structure Introduction (thy : String) (us : List Directives.Update) (old : List QName)
    (p : Plan) (S : Signature O) where
  checked : G.Checked
  permitted : Local ν B thy us old p S
  target : Signature O
  inclusion : S ≤ target
  built : declare G ν B S p.val = some ⟨target, inclusion⟩
  bindings : Bindings G ν p B target

/-- Check finite inhabitation, type slots and all constructor declarations.
Unused or missing routes and imported symbols cannot pass as fresh locals. -/
def check (thy : String) (us : List Directives.Update) (old : List QName)
    (p : Plan) (S : Signature O) : Option (Introduction G ν B thy us old p S) := do
  guard (!H.names.isEmpty)
  let ok ← G.check?
  if permitted : Local ν B thy us old p S then
    match e : declare G ν B S p.val with
    | none => none
    | some ⟨target, incl⟩ => do
      let b ← (bind G ν p B target).toOption
      return ⟨ok, permitted, target, incl, e, b⟩
  else none

/-- The type model interprets a head at all numeric indices.
Constructor declarations in one introduction are at the chosen indices. -/
def region (H : Header) (B : Library O) : Set QName :=
  {q | ∃ (i : H.Index) (μ : Sizes H.lengths), B.name ⟨H.head i, μ⟩ = q}

end Silmaril.Logic.HOL4.FromLem.Datatype.Generated
