module

public import Silmaril.Logic.Lem.Classes.Resolution.Thms

/-! # Tuple arities during Lem dictionary search

Only the search keys use the extra rigid heads. A search symbol stores the
original entry, including its typed factory. No such head enters Core code.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping
open Core

variable {F : Fragment} {n : Nat}

/-- This spelling is outside the Lem identifier grammar. -/
def tupleHead (k : Nat) : TypeCtor := ⟨[], "#tuple", k, 0⟩

def tuple (ts : List (Ty n)) : Ty n :=
  match ts with
  | [a, b] => .prod a b
  | ts => .named (tupleHead ts.length) Fin.elim0 ts.get

/-- Can the grouping be recovered from this Core type alone? Also
exclude a collision with a private search head. -/
def clear : Ty n → Bool
  | .prod _ (.prod ..) => false
  | .prod a b | .arr a b => clear a && clear b
  | .list a => clear a
  | .named c _ ts => c.name != "#tuple" && (List.ofFn fun i => clear (ts i)).all id
  | _ => true

/-- Only used on instance heads, which the source reader requires
to be flat. Preserve the written permutation of their parameters. -/
def components : Ty n → List (Ty n)
  | .prod a b => a :: components b
  | t => [t]

def index (r : Profile) : Profile :=
  let a := r.spec.plain.body
  { r with spec.plain.body := if a matches .prod .. then tuple (components a) else a }

def origins (F : Fragment) : Fragment := ⟨fun _ => Entry F⟩

def indexed (r : Entry F) (h : (index r.profile).Valid) : Entry (origins F) :=
  ⟨index r.profile, h, r⟩

/-- Exactly one key per original factory, at the same priority. -/
inductive Table : List (Entry F) → List (Entry (origins F)) → Prop where
  | nil : Table [] []
  | cons (r : Entry F) (valid : (index r.profile).Valid) {rs keys} :
      (r.profile.tupleArity.isSome || clear r.profile.spec.plain.body) →
      Table rs keys → Table (r :: rs) (indexed r valid :: keys)

def table : (rs : List (Entry F)) → Option {keys // Table rs keys}
  | [] => some ⟨[], .nil⟩
  | r :: rs => do
    if h : (r.profile.tupleArity.isSome || clear r.profile.spec.plain.body) ∧ (index r.profile).Valid then
      let ⟨keys, hk⟩ ← table rs
      return ⟨indexed r h.2 :: keys, .cons r h.2 h.1 hk⟩
    else none

/-- Preserve the original entry at *every* node and the abstract
requirement at every leaf. Rechecking the result type determines the
Core arguments of each factory without any second instance search. -/
inductive Restores : {a b : Goal n} → Evidence (origins F) a → Evidence F b → Prop where
  | need (p : Requirement n) : Restores (.need p) (.need p)
  | use {a b : Goal n} (r : Entry (origins F)) (σ : r.Args n) (h : r.result σ = a)
      (τ : r.factory.Args n) (eq : r.factory.result τ = b)
      (hs : r.factory.profile.spec.needs.length = r.profile.spec.needs.length)
      (xs : ∀ i, Evidence (origins F) (r.premise σ i)) (ys : ∀ i, Evidence F (r.factory.premise τ i)) :
      (∀ i, Restores (xs (i.cast hs)) (ys i)) → Restores (.use r σ h xs) (.use r.factory τ eq ys)

def restore {a : Goal n} (p : Evidence (origins F) a) (b : Goal n) :
    Option {q : Evidence F b // Restores p q} :=
  match p with
  | .need v =>
    if h : b = v.goal then
      match b, h with
      | _, rfl => some ⟨.need v, .need v⟩
    else none
  | .use r σ h xs => do
    if hs : r.factory.profile.spec.needs.length = r.profile.spec.needs.length then
      let ⟨τ, eq⟩ ← r.factory.match? b
      let ys ← collect fun i => restore (xs (i.cast hs)) (r.factory.premise τ i)
      return ⟨_, .use r σ h τ eq hs xs (fun i => (ys i).val) (fun i => (ys i).property)⟩
    else none

def Choice (rs : List (Entry F)) (shape : Ty n) {g : Goal n} (p : Evidence F g) : Prop :=
  ∃ keys, Table rs keys ∧ ∃ e : Evidence (origins F) ⟨g.cls, shape⟩, Selected keys e ∧ Restores e p

def choose (rs : List (Entry F)) (depth : Nat) (g : Goal n) (shape : Ty n) :
    Option {p : Evidence F g // Choice rs shape p} := do
  let ⟨keys, hk⟩ ← table rs
  match he : resolve keys depth ⟨g.cls, shape⟩ with
  | .found e =>
    let ⟨q, hq⟩ ← restore e g
    return ⟨q, keys, hk, e, resolve_selected he, hq⟩
  | _ => none

end Silmaril.Logic.Lem.Classes.Grouping
