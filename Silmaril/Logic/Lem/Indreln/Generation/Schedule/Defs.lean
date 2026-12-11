module

public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs

/-! # Scheduling relational premises by available arguments

Masks index the typed rule telescope. Only variable patterns introduce
bindings. Arbitrary expressions become inputs once their free locals are
known. The proposed permutation is checked independently of the heuristic.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}

abbrev Mask (d : Nat) := Fin d → Bool

def present (q : Inputs T σ δ i) : Mask (σ i).arity := fun j => (q j).isSome

def known {d : Nat} {Γ : Ctx n d} {a : Ty n} (K : Mask d) : Term F Γ a → Bool
  | .var j => K j
  | .global _ | .bool _ => true
  | .app f x => known K f && known K x
  | .lam body => known (Fin.cons true K) body

def Agrees (K : Mask d) (ρ η : @Env n d T δ Γ) : Prop :=
  ∀ j, K j = true → ρ j = η j

def available (a : Atom F σ Γ) (K : Mask d) : Mask (σ a.rel).arity :=
  fun j => known K (a.args j)

def query (M : Model F) (a : Atom F σ Γ) (K : Mask d) (ρ : Env δ Γ) : Inputs T σ δ a.rel :=
  fun j => if available a K j then some ((a.args j).eval M δ ρ) else none

def gain (a : Atom F σ Γ) (input : Mask (σ a.rel).arity) (K : Mask d) : Mask d :=
  fun k => K k || decide (∃ j, input j = true ∧ patternVar (a.args j) = some k)

/-- Never overwrite a binding. Conflicts and nonvariable patterns are
checked against the complete tuples when assembling the witness. -/
def learn (a : Atom F σ Γ) (q : Inputs T σ δ a.rel) (K : Mask d) (ρ : Env δ Γ) : Env δ Γ :=
  fun k => if K k then ρ k else
    ((List.finRange (σ a.rel).arity).findSome? fun j =>
      (q j).bind (bindVar k (a.args j))).getD (ρ k)

def initial (r : Rule F σ) (input : Mask (σ r.head.rel).arity) :=
  gain r.head input (fun _ => false)

def next (r : Rule F σ) (K : Mask r.locals.arity) (j : Child r) :=
  gain (child r j) (fun _ => true) K

abbrev Offers (σ : Signature n m) := (i : Fin m) → Mask (σ i).arity → Bool

/-- Prefer the first premise whose available inputs suffice. Each
successful step removes one occurrence, even for duplicate atoms. -/
def arrange (offers : Offers σ) (r : Rule F σ) :
    Nat → Mask r.locals.arity → List (Child r) → Option (List (Child r))
  | _, K, [] => if ∀ k, K k = true then some [] else none
  | 0, _, _ :: _ => none
  | t+1, K, j :: js => do
    let todo := j :: js
    let h ← todo.find? fun x => offers (child r x).rel (available (child r x) K)
    return h :: (← arrange offers r t (next r K h) (todo.erase h))

def propose (offers : Offers σ) (r : Rule F σ) (input : Mask (σ r.head.rel).arity) :=
  arrange offers r (calls r.premise).length (initial r input) (List.finRange _)

/-- Bounded lookahead. Optimism at a cycle is only used to choose an
order. It never licenses a predicate decision or a function installation. -/
def possible (B : Block F σ) : Nat → Offers σ
  | 0, _, _ => true
  | t+1, i, input => B.rules.all fun r =>
    if h : r.head.rel = i then (propose (possible B t) r (h.symm ▸ input)).isSome else true

def CoversOrder (r : Rule F σ) (input : Mask (σ r.head.rel).arity) (js : List (Child r)) : Prop :=
  js.Perm (List.finRange _) ∧ ∀ k, js.foldl (next r) (initial r input) k = true

instance (r : Rule F σ) (input : Mask (σ r.head.rel).arity) (js : List (Child r)) :
    Decidable (CoversOrder r input js) := by unfold CoversOrder; infer_instance

def order (B : Block F σ) (r : Rule F σ) (input : Mask (σ r.head.rel).arity) :
    Option (List (Child r)) :=
  if ∀ k, initial r input k = true then some (List.finRange _)
  else (propose (possible B m) r input).filter fun js => decide (CoversOrder r input js)

/-- A missing local may be enumerated only if its *entire* carrier is
available. Bound the number of missing Booleans, not the known inputs. -/
def Residual (Γ : Ctx n d) (K : Mask d) : Prop :=
  (List.finRange d).countP (fun j => !K j) ≤ 8 ∧ ∀ j, K j = false → Γ j = .bool

instance (Γ : Ctx n d) (K : Mask d) : Decidable (Residual Γ K) := by
  unfold Residual; infer_instance

def remaining (r : Rule F σ) (p : Mask (σ r.head.rel).arity) (js : List (Child r)) :=
  js.foldl (next r) (initial r p)

/-- Preserve any binding order found by the scheduler. With residual
Boolean slots, try source order and check every child request as usual. -/
def layout (B : Block F σ) (r : Rule F σ) (p : Mask (σ r.head.rel).arity) : Option (List (Child r)) :=
  match order B r p with
  | some js => some js
  | none =>
    let js := List.finRange _
    if Residual r.locals.types (remaining r p js) then some js else none

def follows (offers : Offers σ) (r : Rule F σ) : Mask r.locals.arity → List (Child r) → Bool
  | _, [] => true
  | K, j :: js => offers (child r j).rel (available (child r j) K) && follows offers r (next r K j) js

/-- Sufficient fuel for every valuation at this mask. The recursion
checks the actual chosen calls and rejects any unfinished path. -/
def bounded (B : Block F σ) : Nat → Offers σ
  | 0, _, _ => false
  | t+1, i, input => B.rules.all fun r =>
    if h : r.head.rel = i then
      let p := h.symm ▸ input
      conjunctive r.premise && (layout B r p).any (follows (bounded B t) r (initial r p))
    else true

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
