module

public import Silmaril.Logic.Lem.Classes.Adapter.Declaration
public import Silmaril.Logic.Lem.Classes.Resolution.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Source

/-! # Dictionary premises at the declaration of a logical claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (Key Frame World)

/-- A method comes from its actual slot. A signed definition must
agree with the entire frozen qualification, even when two prefixes
have the same erased Core type. -/
inductive Frozen (info : Inventory) (k : Key) (s : Scheme) : Qualified → Prop where
  | method (c : Class) (i : c.Field) :
      info.context.methods.lookup k = some ⟨c, i⟩ → k = methodKey c i →
      (c.signature i).lower = s → Frozen info k s (c.signature i)
  | value (q : Qualified) :
      info.context.methods.lookup k = none → info.context.qualified.lookup k = some q →
      (info.specs.lookup k).all (fun spec => decide (spec.2 = q)) →
      q.lower = s → Frozen info k s q

def frozen (info : Inventory) (k : Key) (s : Scheme) : Option {q // Frozen info k s q} :=
  letI := Library.Adapter.sameScheme
  match hm : info.context.methods.lookup k with
  | some ⟨c, i⟩ =>
    if h : k = methodKey c i ∧ (c.signature i).lower = s then
      some ⟨_, .method c i hm h.1 h.2⟩ else none
  | none =>
    match hq : info.context.qualified.lookup k with
    | none => none
    | some q =>
      if h : (info.specs.lookup k).all (fun spec => decide (spec.2 = q)) ∧ q.lower = s then
        some ⟨_, .value q hm hq h.1 h.2⟩ else none

/-- Only the lookup is used by `load`. No model from this view enters the claim. -/
def claimFrame (f : Frame) : World where
  frag := f.frag
  lookup := f.lookup
  data := f.data
  lists := f.lists
  model := fun s _ δ => (s.body.denote δ).point
  types := f.types
  runtime := f.runtime

variable {F : Fragment} {n : Nat}

/-- No group may be guessed from an ambiguous product. -/
def claimTree (rs : List (Entry F)) (g : Goal n) :
    Option {e : Evidence F g // TupleShape.clear g.arg ∧ Selected rs e} :=
  if h : TupleShape.clear g.arg then
    match hr : resolve rs 512 g with
    | .found e => some ⟨e, h, resolve_selected hr⟩
    | _ => none
  else none

def claimSlots (needs : List (Requirement n)) : List (String × Ty n) :=
  needs.map fun p => (dictionaryName p, p.goal.dict)

/-- Every entry in the prefix is a leaf of the selected tree of an
actual requirement, in order. Conversely every such leaf is included. -/
def ClaimLeaves (rs : List (Entry F)) (q : Qualified) (σ : Fin q.plain.arity → Ty n)
    (xs : List (String × Ty n)) : Prop :=
  ∃ es : ∀ i, Evidence F (q.goals σ i),
    (∀ i, TupleShape.clear (q.goals σ i).arg ∧ Selected rs (es i)) ∧
    xs = claimSlots (List.ofFn (fun i => (es i).requirements)).flatten

def claimLeaves (rs : List (Entry F)) (q : Qualified) (σ : Fin q.plain.arity → Ty n) :
    Option {xs // ClaimLeaves rs q σ xs} := do
  let es ← collect fun i => claimTree rs (q.goals σ i)
  return ⟨_, fun i => (es i).val, fun i => (es i).property, rfl⟩

/-- Both the public name and all instance factories have their frozen
schemes in the very frame where the claim occurs. -/
structure ClaimUse (f : Frame) (info : Inventory) (k : Key) (s : Scheme) where
  sig : Qualified
  frozen : Frozen info k s sig
  present : (f.lookup k).map Sigma.fst = some s
  table : List (Entry f.frag)
  installed : Installed (claimFrame f) info.context.factories table

def claimUse (f : Frame) (info : Inventory) (k : Key) (s : Scheme) :
    Option (ClaimUse f info k s) := do
  let ⟨q, hq⟩ ← frozen info k s
  letI := Library.Adapter.sameScheme
  if h : (f.lookup k).map Sigma.fst = some s then do
    let ⟨rs, hr⟩ ← load (claimFrame f) info.context.factories
    return ⟨q, hq, h, rs, hr⟩
  else none

def ClaimUse.inputs {f info k s} (u : ClaimUse f info k s) : Elaboration.ClaimInputs u.sig.plain :=
  fun σ => (claimLeaves u.table u.sig σ).map Subtype.val

theorem ClaimUse.admissible {f info k s} (u : ClaimUse f info k s)
    {σ : Fin u.sig.plain.arity → Ty n} {xs} (h : u.inputs σ = some xs) :
    ClaimLeaves u.table u.sig σ xs := by
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact p.property

/-- Refuse a mistyped registered slot without falling back to a
different component. Unregistered keys remain ordinary. -/
def claimOffer (f : Frame) (info : Inventory) (k : Key) (s : Scheme) :
    Option (Σ a, Elaboration.ClaimInputs a) :=
  match claimUse f info k s with
  | some u => some ⟨u.sig.plain, @u.inputs⟩
  | none =>
    if (info.context.methods.lookup k).isSome || (info.context.qualified.lookup k).isSome then
      some ⟨s, fun _ => none⟩
    else none

/-- Successful inputs belong to this exact declaration and ordered
instance table. The signature includes the class and parameter index
of every constraint, including those with an empty dictionary. -/
def AdmissibleInputs (f : Frame) (info : Inventory) (k : Key) (s a : Scheme)
    (σ : Fin a.arity → Ty n) (xs : List (String × Ty n)) : Prop :=
  (f.lookup k).map Sigma.fst = some s ∧
  ∃ needs rs, Frozen info k s ⟨a, needs⟩ ∧ Installed (claimFrame f) info.context.factories rs ∧
    ClaimLeaves rs ⟨a, needs⟩ σ xs

end Silmaril.Logic.Lem.Classes.Adapter
