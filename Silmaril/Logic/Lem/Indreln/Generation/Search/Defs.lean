module

public import Silmaril.Logic.Lem.Indreln.Generation.Defs
public import Silmaril.Logic.Lem.Core.Curried.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Mode-directed search

Search matches inputs before evaluating guards and fully determined
subgoals. Every local must be recoverable from the head inputs. A depth
limit and a missing binding are errors, distinct from an empty result.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}

inductive Failure where
  | depth
  | undetermined (label : String)
  | disjunction (label : String)
  | unsupportedMode
  deriving Repr, DecidableEq

/-- `none` marks an output position. -/
abbrev Inputs (T : TypeModel) (σ : Signature n m) (δ : TyEnv n) (i : Fin m) :=
  ∀ j, Option (Val δ ((σ i).types j))

def Fits (q : Inputs T σ δ i) (xs : Args T σ δ i) : Prop :=
  (fun j => (q j).getD (xs j)) = xs

def ground (xs : Args T σ δ i) : Inputs T σ δ i := fun j => some (xs j)

/-- Collect in source order without recomputing recursive calls. -/
def gather {E : Type} : {k : Nat} → {α : Fin k → Type} →
    (∀ j, Except E (α j)) → Except E (∀ j, α j)
  | 0, _, _ => .ok fun j => j.elim0
  | _ + 1, _, f => do
    let a ← f 0
    let as ← gather fun j => f j.succ
    return consArg a as

def combinations : {k : Nat} → {α : Fin k → Type} → (∀ j, List (α j)) → List (∀ j, α j)
  | 0, _, _ => [fun j => j.elim0]
  | _ + 1, _, f =>
    let rest := combinations fun j => f j.succ
    (f 0).flatMap fun x => rest.map (Fin.cons x)

/-- Recover a local bound by a variable pattern. Repeated occurrences
and non-variable expressions are checked against the entire head later. -/
def bindVar (i : Fin d) : {a : Ty n} → Term F Γ a → Val δ a → Option (Val δ (Γ i))
  | _, .var j, x => if h : j = i then some (h ▸ x) else none
  | _, _, _ => none

def bindings (r : Rule F σ) (q : Inputs T σ δ r.head.rel) :
    Except Failure (Env δ r.locals.types) :=
  gather fun i =>
    let x := (List.finRange (σ r.head.rel).arity).findSome? fun j =>
      (q j).bind (bindVar i (r.head.args j))
    match x with
    | some a => .ok a
    | none => .error (.undetermined r.name)

/-- A checkable criterion for the variable patterns supported by this search. -/
def patternVar : {a : Ty n} → Term F Γ a → Option (Fin d)
  | _, .var j => some j
  | _, _ => none

def Covers (r : Rule F σ) (input : Fin (σ r.head.rel).arity → Bool) : Prop :=
  ∀ k, ∃ j, input j = true ∧ patternVar (r.head.args j) = some k

instance (r : Rule F σ) (input : Fin (σ r.head.rel).arity → Bool) :
    Decidable (Covers r input) := by unfold Covers; infer_instance

abbrev Directions (σ : Signature n m) := (i : Fin m) → Fin (σ i).arity → Bool

def HasInputs (dirs : Directions σ) (q : Inputs T σ δ i) : Prop :=
  ∀ j, dirs i j = true → (q j).isSome

abbrev Search (T : TypeModel) (δ : TyEnv n) (B : Block F σ) :=
  (i : Fin m) → Inputs T σ δ i → Except Failure (List (Witness T δ B i))

variable (M : Model F) (eqs : EqualArgs T σ δ)

def step (rec : Search T δ B) (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) :
    Except Failure (List (Witness T δ B (clause B k).head.rel)) := do
  let r := clause B k
  if !(conjunctive r.premise) then throw (.disjunction r.name)
  let ρ ← bindings r q
  let xs := (r.head.fact M δ ρ).2
  if guards M δ ρ r.premise = true ∧ agrees eqs (some (fun j => (q j).getD (xs j))) xs = true then
    let choices ← gather fun j : Child r =>
      rec (child r j).rel (ground ((child r j).fact M δ ρ).2)
    return (combinations choices).map (.node k ρ)
  else return []

def branch (rec : Search T δ B) (k : Slot B) (q : Inputs T σ δ i) :
    Except Failure (List (Witness T δ B i)) :=
  if h : (clause B k).head.rel = i then h ▸ step M eqs rec k (h.symm ▸ q) else .ok []

/-- The pinned converter prepends twice, restoring source clause order. -/
def run (B : Block F σ) : Nat → Search T δ B
  | 0, _, _ => .error .depth
  | k + 1, _, q => do
    let bs ← gather fun j => branch M eqs (run B k) j q
    return (List.finRange B.rules.length).flatMap bs

/-- Applicability does not prescribe how to find an assignment. Calls
are justified separately by the finite derivations of the children. -/
def Applicable (r : Rule F σ) (q : Inputs T σ δ r.head.rel) (ρ : Env δ r.locals.types) : Prop :=
  (conjunctive r.premise = true ∧ r.premise.holds M δ (fun _ => Set.univ) ρ) ∧
    Fits q (r.head.fact M δ ρ).2

abbrev Forest (T : TypeModel) (δ : TyEnv n) (B : Block F σ) :=
  (i : Fin m) → Inputs T σ δ i → List (Witness T δ B i)

/-- Rule instances for modes that determine the assignment uniquely.
For each constructor enumerate the Cartesian product of the lists of
its children's derivations, leftmost child first. -/
noncomputable def instances (prev : Forest T δ B) (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) :
    List (Witness T δ B (clause B k).head.rel) := by
  classical
  let r := clause B k
  exact if h : ∃! ρ, Applicable M r q ρ then
    let ρ := h.choose
    let sub := fun j : Child r => prev (child r j).rel (ground ((child r j).fact M δ ρ).2)
    (combinations sub).map (.node k ρ)
  else []

/-- Ordered clause semantics bounded by derivation height. The empty
forest at height zero contributes no derivations. -/
noncomputable def derivations (B : Block F σ) : Nat → Forest T δ B
  | 0, _, _ => []
  | d+1, i, q => (List.finRange B.rules.length).flatMap fun k =>
    if h : (clause B k).head.rel = i then h ▸ instances M (derivations B d) k (h.symm ▸ q)
    else []

/-- A sufficient termination condition on the chosen calls. It only
inspects rule heads, tests and immediate subgoals. -/
structure Ranking (B : Block F σ) where
  domain : (i : Fin m) → Inputs T σ δ i → Prop
  rank : (i : Fin m) → Inputs T σ δ i → Nat
  bound : ∀ r ∈ B.rules, ∀ q, domain r.head.rel q →
    conjunctive r.premise = true ∧ ∃ ρ, bindings r q = .ok ρ
  descends : ∀ r ∈ B.rules, ∀ q ρ, domain r.head.rel q →
    guards M δ ρ r.premise = true → Fits q (r.head.fact M δ ρ).2 →
    ∀ j, let a := child r j
         let qs := ground (a.fact M δ ρ).2
         domain a.rel qs ∧ rank a.rel qs < rank r.head.rel q

end Silmaril.Logic.Lem.Indreln.Generation
