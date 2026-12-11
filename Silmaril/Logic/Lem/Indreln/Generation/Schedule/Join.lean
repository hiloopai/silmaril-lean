module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Defs

/-! # Ordered joins of premise derivations

Each path picks one witness per occurrence. The partial environment
determines the next query. The final witness stores children in the
rule's order, independently of the order of queries.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}

def point (δ : TyEnv n) (Γ : Ctx n d) : @Env n d T δ Γ := fun j => ((Γ j).denote δ).point

def tests (M : Model F) (K : Mask d) (ρ : @Env n d T δ Γ) : Premise F σ Γ → Bool
  | .test e => !known K e || e.eval M δ ρ
  | .call _ => true
  | .both p q => tests M K ρ p && tests M K ρ q
  | .either _ _ => false

/-- Compare only positions known on both sides. -/
def compatible (eqs : EqualArgs T σ δ) (p q : Inputs T σ δ i) : Bool :=
  let xs := fun j => (p j).getD (point δ (σ i).types j)
  agrees eqs (some fun j => if (p j).isSome then (q j).getD (xs j) else xs j) xs

def Accepts (M : Model F) (q : Inputs T σ δ i) (w : Witness T δ B i) : Prop :=
  ∃ xs, Valid M w xs ∧ Fits q xs

def accepts (M : Model F) (eqs : EqualArgs T σ δ) (q : Inputs T σ δ i)
    (w : Witness T δ B i) : Bool :=
  (check M eqs w).any fun xs => agrees eqs (some fun j => (q j).getD (xs j)) xs

/-- A finite sequence of dependent queries. The continuations can
branch over arbitrary carriers without enumerating those carriers. -/
inductive Join (T : TypeModel) (δ : TyEnv n) (B : Block F σ) (i : Fin m) where
  | finish (ws : List (Witness T δ B i))
  | ask (j : Fin m) (q : Inputs T σ δ j) (more : Witness T δ B j → Join T δ B i)

abbrev Children (T : TypeModel) (δ : TyEnv n) (B : Block F σ) (r : Rule F σ) :=
  (j : Child r) → List (Witness T δ B (child r j).rel)

variable (M : Model F) (eqs : EqualArgs T σ δ)

def walk (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (js : List (Child (clause B k))) (K : Mask (clause B k).locals.arity)
    (ρ : Env δ (clause B k).locals.types) (sub : Children T δ B (clause B k)) :
    Join T δ B (clause B k).head.rel :=
  let r := clause B k
  if tests M K ρ r.premise && compatible eqs (query M r.head K ρ) q then
    match js with
    | [] => .finish ((combinations sub).map (.node k ρ))
    | j :: rest =>
      let a := child r j
      .ask a.rel (query M a K ρ) fun w =>
        walk k q rest (next r K j) (learn a (ground (conclusion M w)) K ρ)
          (Function.update sub j [w])
  else .finish []

def start (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) (js : List (Child (clause B k))) :=
  let r := clause B k
  walk M eqs k q js (initial r (present q))
    (learn r.head q (fun _ => false) (point δ r.locals.types)) (fun _ => [])

/-- An error in any alternative aborts the entire enumeration. -/
def collect {α β : Type} (f : α → Except Failure (List β)) : List α → Except Failure (List β)
  | [] => .ok []
  | x :: xs => do
    let ys ← f x
    return ys ++ (← collect f xs)

def Join.eval (rec : Search T δ B) (q : Inputs T σ δ i) :
    Join T δ B i → Except Failure (List (Witness T δ B i))
  | .finish ws => .ok (ws.filter (accepts M eqs q))
  | .ask j p more => do
    let ws ← rec j p
    collect (fun w => (more w).eval rec q) ws

def step (rec : Search T δ B) (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) :
    Except Failure (List (Witness T δ B (clause B k).head.rel)) :=
  let r := clause B k
  if conjunctive r.premise then
    match order B r (present q) with
    | some js => (start M eqs k q js).eval M eqs rec q
    | none => .error (.undetermined r.name)
  else .error (.disjunction r.name)

def branch (rec : Search T δ B) (q : Inputs T σ δ i) (k : Slot B) :
    Except Failure (List (Witness T δ B i)) :=
  if h : (clause B k).head.rel = i then h ▸ step M eqs rec k (h.symm ▸ q) else .ok []

def run (B : Block F σ) : Nat → Search T δ B
  | 0, _, _ => .error .depth
  | k+1, _, q => collect (branch M eqs (run B k) q) (List.finRange B.rules.length)

/-- Height semantics for the chosen order. Each leaf is a rule
instance justified by validity. The ordered sum at a call ranges over
the preceding forest, retaining every occurrence. -/
noncomputable def Join.paths (prev : Forest T δ B) (q : Inputs T σ δ i) :
    Join T δ B i → List (Witness T δ B i)
  | .finish ws => @List.filter _ (fun w => @decide _ (Classical.propDecidable (Accepts M q w))) ws
  | .ask j p more => (prev j p).flatMap fun w => (more w).paths prev q

noncomputable def derivations (B : Block F σ) : Nat → Forest T δ B
  | 0, _, _ => []
  | d+1, i, q => (List.finRange B.rules.length).flatMap fun k =>
    if h : (clause B k).head.rel = i then
      let p := h.symm ▸ q
      match order B (clause B k) (present p) with
      | none => []
      | some js => h ▸ (start M (fun _ => Classical.typeDecidableEq _) k p js).paths M (derivations B d) p
    else []

/-- Inspect the requests along every semantically possible continuation,
including the request itself even when it has no answers. -/
def Join.requests (P : ∀ j, Inputs T σ δ j → Prop) : Join T δ B i → Prop
  | .finish _ => True
  | .ask j p more => P j p ∧ ∀ w, Accepts M p w → (more w).requests P

def Admits (B : Block F σ) (P : ∀ j, Inputs T σ δ j → Prop) (q : Inputs T σ δ i) : Prop :=
  ∀ (k : Slot B) (h : (clause B k).head.rel = i),
    let p := h.symm ▸ q
    conjunctive (clause B k).premise = true ∧ ∃ js, order B (clause B k) (present p) = some js ∧
      (start M eqs k p js).requests M P

/-- A value-dependent alternative to the static height check. -/
structure Ranking (B : Block F σ) where
  domain : ∀ j, Inputs T σ δ j → Prop
  rank : ∀ j, Inputs T σ δ j → Nat
  decreases : ∀ i q, domain i q → Admits M eqs B (fun j p => domain j p ∧ rank j p < rank i q) q

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
