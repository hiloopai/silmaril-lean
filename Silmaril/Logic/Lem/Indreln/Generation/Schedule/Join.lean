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
    (ρ : Env δ (clause B k).locals.types) (sub : Children T δ B (clause B k))
    (finish : Env δ (clause B k).locals.types → List (Env δ (clause B k).locals.types)
      := fun η => [η]) :
    Join T δ B (clause B k).head.rel :=
  let r := clause B k
  if tests M K ρ r.premise && compatible eqs (query M r.head K ρ) q then
    match js with
    | [] => .finish ((finish ρ).flatMap fun η => (combinations sub).map (.node k η))
    | j :: rest =>
      let a := child r j
      .ask a.rel (query M a K ρ) fun w =>
        walk k q rest (next r K j) (learn a (ground (conclusion M w)) K ρ)
          (Function.update sub j [w]) finish
  else .finish []

/-- Recover a seed from the input tuple, join same-block premises, then
supply any remaining locals. A failed inversion can rule out the clause
only if the recovery law holds. -/
structure Recipe (T : TypeModel) (δ : TyEnv n) (r : Rule F σ) where
  mask : Mask r.locals.arity
  seed : Option (@Env n _ T δ r.locals.types)
  order : List (Child r)
  finish : @Env n _ T δ r.locals.types → List (@Env n _ T δ r.locals.types)

/-- Sufficient local conditions independent of recursive derivations and
search. Extra candidate assignments are harmless because every node is checked. -/
def Recipe.Covers {r : Rule F σ} (p : Recipe T δ r) (q : Inputs T σ δ r.head.rel) : Prop :=
  p.order.Perm (List.finRange _) ∧ ∀ η, guards M δ η r.premise = true → Fits q (r.head.fact M δ η).2 →
    (∃ ρ, p.seed = some ρ ∧ Agrees p.mask ρ η) ∧
    (∀ ρ, Agrees (p.order.foldl (next r) p.mask) ρ η → η ∈ p.finish ρ)

def Recipe.start (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (p : Recipe T δ (clause B k)) : Join T δ B (clause B k).head.rel :=
  match p.seed with
  | none => .finish []
  | some ρ => walk M eqs k q p.order p.mask ρ (fun _ => []) p.finish

abbrev Planner (T : TypeModel) (δ : TyEnv n) (B : Block F σ) :=
  (k : Slot B) → Inputs T σ δ (clause B k).head.rel → Option (Recipe T δ (clause B k))

def Complete (plan : Planner T δ B) : Prop :=
  ∀ k q p, plan k q = some p → p.Covers M q

/-- A sufficient condition for at most one derivation, including
multiplicity. No claim of existence or termination is implied. -/
def SingleBranch (plan : Planner T δ B) : Prop :=
  ∃ pick : ∀ i, Inputs T σ δ i → Option (Slot B), ∀ k q p, plan k q = some p →
    p.seed.isSome → pick _ q = some k ∧ ∀ ρ, (p.finish ρ).length ≤ 1

def candidates (K : Mask d) (ρ : @Env n d T δ Γ) : List (Env δ Γ) :=
  if ∀ j, K j = true then [ρ]
  else combinations fun j =>
    if K j then [ρ j] else if h : Γ j = .bool then h.symm ▸ [false, true] else []

def automatic (r : Rule F σ) (q : Inputs T σ δ r.head.rel) (js : List (Child r)) : Recipe T δ r :=
  ⟨initial r (present q), some (learn r.head q (fun _ => false) (point δ r.locals.types)),
   js, candidates (remaining r (present q) js)⟩

def inferPlan (B : Block F σ) : Planner T δ B := fun k q =>
  (layout B (clause B k) (present q)).map (automatic (clause B k) q)

def start (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) (js : List (Child (clause B k))) :=
  (automatic (clause B k) q js).start M eqs k q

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

def stepWith (plan : Planner T δ B) (rec : Search T δ B) (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) :
    Except Failure (List (Witness T δ B (clause B k).head.rel)) :=
  let r := clause B k
  if conjunctive r.premise then
    match plan k q with
    | some p => (p.start M eqs k q).eval M eqs rec q
    | none => .error (.undetermined r.name)
  else .error (.disjunction r.name)

def branchWith (plan : Planner T δ B) (rec : Search T δ B) (q : Inputs T σ δ i) (k : Slot B) :
    Except Failure (List (Witness T δ B i)) :=
  if h : (clause B k).head.rel = i then h ▸ stepWith M eqs plan rec k (h.symm ▸ q) else .ok []

def runWith (plan : Planner T δ B) : Nat → Search T δ B
  | 0, _, _ => .error .depth
  | k+1, _, q => collect (branchWith M eqs plan (runWith plan k) q) (List.finRange B.rules.length)

abbrev step (rec : Search T δ B) (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) :=
  stepWith M eqs (inferPlan B) rec k q

abbrev branch (rec : Search T δ B) (q : Inputs T σ δ i) (k : Slot B) :=
  branchWith M eqs (inferPlan B) rec q k

abbrev run (B : Block F σ) := runWith M eqs (inferPlan B)

/-- Height semantics for the chosen order. Each leaf is a rule
instance justified by validity. The ordered sum at a call ranges over
the preceding forest, retaining every occurrence. -/
noncomputable def Join.paths (prev : Forest T δ B) (q : Inputs T σ δ i) :
    Join T δ B i → List (Witness T δ B i)
  | .finish ws => @List.filter _ (fun w => @decide _ (Classical.propDecidable (Accepts M q w))) ws
  | .ask j p more => (prev j p).flatMap fun w => (more w).paths prev q

noncomputable def derivationsWith (plan : Planner T δ B) : Nat → Forest T δ B
  | 0, _, _ => []
  | d+1, i, q => (List.finRange B.rules.length).flatMap fun k =>
    if h : (clause B k).head.rel = i then
      let p := h.symm ▸ q
      match plan k p with
      | none => []
      | some a => h ▸ (a.start M (fun _ => Classical.typeDecidableEq _) k p).paths M (derivationsWith plan d) p
    else []

noncomputable abbrev derivations (B : Block F σ) : Nat → Forest T δ B :=
  derivationsWith M (inferPlan B)

/-- Inspect the requests along every semantically possible continuation,
including the request itself even when it has no answers. -/
def Join.requests (P : ∀ j, Inputs T σ δ j → Prop) : Join T δ B i → Prop
  | .finish _ => True
  | .ask j p more => P j p ∧ ∀ w, Accepts M p w → (more w).requests P

def AdmitsWith (plan : Planner T δ B) (P : ∀ j, Inputs T σ δ j → Prop) (q : Inputs T σ δ i) : Prop :=
  ∀ (k : Slot B) (h : (clause B k).head.rel = i),
    let p := h.symm ▸ q
    conjunctive (clause B k).premise = true ∧ ∃ a, plan k p = some a ∧
      (a.start M eqs k p).requests M P

/-- A value-dependent alternative to the static height check. -/
structure RankingWith (plan : Planner T δ B) where
  domain : ∀ j, Inputs T σ δ j → Prop
  rank : ∀ j, Inputs T σ δ j → Nat
  decreases : ∀ i q, domain i q → AdmitsWith M eqs plan (fun j p => domain j p ∧ rank j p < rank i q) q

abbrev Admits (B : Block F σ) (P : ∀ j, Inputs T σ δ j → Prop) (q : Inputs T σ δ i) :=
  AdmitsWith M eqs (inferPlan B) P q

abbrev Ranking (B : Block F σ) := RankingWith M eqs (inferPlan B)

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
