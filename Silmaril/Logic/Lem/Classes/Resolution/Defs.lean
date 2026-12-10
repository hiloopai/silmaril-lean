module

public import Silmaril.Logic.Lem.Classes.Dictionary.Defs
public import Silmaril.Logic.Lem.Inference.Defs

/-! # Ordered Lem instance search after type inference -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable {F G : Fragment} {n k : Nat}

def isParam : Ty n → Bool
  | .param _ => true
  | _ => false

def tupleParams : Ty n → Bool
  | .prod a b => isParam a && tupleParams b
  | t => isParam t

/-- The ordinary head has one rigid constructor and only parameters below it. -/
def flat : Ty n → Bool
  | .param _ => false
  | .bool | .nat => true
  | .list a => isParam a
  | .arr a b => isParam a && isParam b
  | .prod a b => isParam a && tupleParams b
  | .named c _ ts => c.numArity == 0 && decide (∀ i, isParam (ts i))

def parameters (s : Core.Scheme) : List Nat := (Inference.instantiate (n := 0) s 0).vars

def Qualified.Valid (s : Qualified) : Prop :=
  s.needs.Nodup ∧ s.needs.all (fun p => !p.cls.isInline)

instance (s : Qualified) : Decidable s.Valid := by unfold Qualified.Valid; infer_instance

/-- In an instance header the plain scheme body is the carrier. -/
structure Profile where
  cls : Class
  spec : Qualified
  isDefault : Bool := false

def Profile.Valid (r : Profile) : Prop :=
  (if r.isDefault then isParam r.spec.plain.body else flat r.spec.plain.body) = true ∧
    r.spec.Valid ∧ (parameters r.spec.plain).Nodup ∧
    ∀ i : Fin r.spec.plain.arity, i.val ∈ parameters r.spec.plain

instance (r : Profile) : Decidable r.Valid := by unfold Profile.Valid; infer_instance

def Profile.builder (r : Profile) : Qualified :=
  ⟨⟨r.spec.plain.arity, r.cls.dict r.spec.plain.body⟩, r.spec.needs⟩

structure Entry (F : Fragment) where
  profile : Profile
  valid : profile.Valid
  factory : F.Const profile.builder.lower

def Entry.map (f : Hom F G) (r : Entry F) : Entry G :=
  ⟨r.profile, r.valid, f _ r.factory⟩

abbrev Entry.Args (r : Entry F) (n : Nat) := Fin r.profile.spec.plain.arity → Ty n

def Entry.result (r : Entry F) (σ : r.Args n) : Goal n :=
  ⟨r.profile.cls, r.profile.spec.plain.body.subst σ⟩

abbrev Entry.Index (r : Entry F) := Fin r.profile.spec.needs.length

def Entry.premise (r : Entry F) (σ : r.Args n) (i : r.Index) : Goal n :=
  r.profile.spec.goals σ i

/-- The wanted type is rigid. Only the instance parameters may be solved. -/
def matchArgs (s : Core.Scheme) (a : Ty n) : Option (Fin s.arity → Ty n) :=
  let cs := [(Inference.instantiate s 0, Inference.Pattern.encode Inference.Pattern.rigid a)]
  (Inference.solve cs).map fun μ i => Inference.Pattern.decode Ty.param (fun _ => .bool) (μ i.val)

def Entry.match? (r : Entry F) (g : Goal n) : Option {σ : r.Args n // r.result σ = g} := do
  if r.profile.cls ≠ g.cls then none else
    let σ ← matchArgs r.profile.spec.plain g.arg
    if h : r.result σ = g then some ⟨σ, h⟩ else none

/-- Leaves require dictionary parameters. Every internal node identifies
a particular Core factory at a checked instance. -/
inductive Evidence (F : Fragment) {n : Nat} : Goal n → Type where
  | need (p : Requirement n) : Evidence F p.goal
  | use {g} (r : Entry F) (σ : r.Args n) (eq : r.result σ = g)
      (children : ∀ i, Evidence F (r.premise σ i)) : Evidence F g

def Evidence.map (f : Hom F G) : {g : Goal n} → Evidence F g → Evidence G g
  | _, .need q => .need q
  | _, .use r σ eq xs => .use (r.map f) σ eq fun i => (xs i).map f

/-- Independent finite Horn derivability. A parameter goal remains an
obligation, regardless of which defaults are visible. -/
inductive Derivable (rs : List (Entry F)) : Goal n → Prop where
  | need (p : Requirement n) : Derivable rs p.goal
  | use {g} (r : Entry F) (σ : r.Args n) :
      r ∈ rs → r.result σ = g → isParam g.arg = false →
      (∀ i, Derivable rs (r.premise σ i)) → Derivable rs g

def Viable (rs : List (Entry F)) (g : Goal n) (r : Entry F) : Prop :=
  ∃ σ, r.result σ = g ∧ ∀ i, Derivable rs (r.premise σ i)

/-- Each chosen factory precedes every other viable candidate in this table. -/
inductive Selected (rs : List (Entry F)) : {g : Goal n} → Evidence F g → Prop where
  | need (p : Requirement n) : Selected rs (.need p)
  | use {g} (r : Entry F) (σ : r.Args n) (eq : r.result σ = g)
      (children : ∀ i, Evidence F (r.premise σ i)) :
      isParam g.arg = false →
      (∃ left right, rs = left ++ r :: right ∧ ∀ q ∈ left, ¬ Viable rs g q) →
      (∀ i, Selected rs (children i)) → Selected rs (.use r σ eq children)

/-- Exhaustion is inconclusive and never licenses trying a later candidate. -/
inductive Search (α : Type) where
  | found (x : α)
  | missing
  | exhausted

namespace Search

def all : {k : Nat} → {β : Fin k → Type} → (∀ i, Search (β i)) → Search (∀ i, β i)
  | 0, _, _ => .found (fun i => Fin.elim0 i)
  | _ + 1, _, f =>
    match f 0 with
    | .missing => .missing
    | .exhausted => .exhausted
    | .found x =>
      match all (fun i => f i.succ) with
      | .missing => .missing
      | .exhausted => .exhausted
      | .found xs => .found (Fin.cases x xs)

def first (sub : (g : Goal n) → Search (Evidence F g)) (g : Goal n) :
    List (Entry F) → Search (Evidence F g)
  | [] => .missing
  | r :: rest =>
    match r.match? g with
    | none => first sub g rest
    | some ⟨σ, eq⟩ =>
      match all (fun i => sub (r.premise σ i)) with
      | .missing => first sub g rest
      | .exhausted => .exhausted
      | .found xs => .found (.use r σ eq xs)

end Search

/-- Register a new entry by prepending it. Search depth limits recursive
default prerequisites, which need not get structurally smaller. -/
def resolve (rs : List (Entry F)) (depth : Nat) (g : Goal n) : Search (Evidence F g) :=
  match g with
  | ⟨c, .param i⟩ => .found (.need ⟨c, i⟩)
  | g => match depth with
    | 0 => .exhausted
    | k + 1 => Search.first (resolve rs k) g rs

def Evidence.root {g : Goal n} : Evidence F g → Option (Entry F)
  | .need _ => none
  | .use r .. => some r

/-- In a valid tuple head all components are distinct parameters and
every parameter occurs. The bound arity identifies the flat tuple. -/
def Profile.tupleArity (r : Profile) : Option Nat :=
  if r.spec.plain.body matches .prod .. then some r.spec.plain.arity else none

/-- During registration a default can pass the same head on as a
prerequisite. A matching ordinary instance only asks for parameters.
Keep tuple candidates of the declared arity throughout that search. -/
def overlapTable (rs : List (Entry F)) (p : Profile) : List (Entry F) :=
  rs.filter fun r => r.profile.tupleArity.isNone || r.profile.tupleArity == p.tupleArity

/-- Install newest first, returning the ordinary instance to warn about.
Exhausted overlap search leaves registration to the caller. -/
def register (rs : List (Entry F)) (depth : Nat) (r : Entry F) :
    Option (List (Entry F) × Option (Entry F)) :=
  match resolve (overlapTable rs r.profile) depth (r.result Ty.param) with
  | .exhausted => none
  | .missing => some (r :: rs, none)
  | .found p => some (r :: rs, p.root.filter fun old => !old.profile.isDefault)

def Evidence.requirements {g : Goal n} : Evidence F g → List (Requirement n)
  | .need p => [p]
  | .use _ _ _ xs => (List.ofFn fun i => (xs i).requirements).flatten

variable {d : Nat} {Γ : Ctx n d} {g : Goal n}

/-- Apply a particular implementation. Its identity is retained in the Core reference. -/
def Entry.call (r : Entry F) (σ : r.Args n) (eq : r.result σ = g)
    (xs : ∀ i, Term F Γ (r.premise σ i).dict) : Term F Γ g.dict :=
  have h : r.profile.builder.plain.body.subst σ = g.dict :=
    (r.profile.cls.subst_dict r.profile.spec.plain.body σ).trans (congrArg Goal.dict eq)
  h ▸ r.profile.builder.apply r.factory σ xs

abbrev Given (F : Fragment) (Γ : Ctx n d) := (p : Requirement n) → Option (Term F Γ p.goal.dict)

/-- Evidence is realized only if the caller supplies every parameter dictionary. -/
inductive Builds (env : Given F Γ) : {g : Goal n} → Evidence F g → Term F Γ g.dict → Prop where
  | need (p : Requirement n) {t} : env p = some t → Builds env (.need p) t
  | use {g : Goal n} (r : Entry F) (σ : r.Args n) (eq : r.result σ = g)
      (cs : ∀ i, Evidence F (r.premise σ i)) (xs : ∀ i, Term F Γ (r.premise σ i).dict) :
      (∀ i, Builds env (cs i) (xs i)) → Builds env (.use r σ eq cs) (r.call σ eq xs)

/-- Sequence a finite dependent family, using the first missing slot as failure. -/
def collect : {k : Nat} → {β : Fin k → Type} → (∀ i, Option (β i)) → Option (∀ i, β i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | _ + 1, _, f => do
    let x ← f 0
    let xs ← collect (fun i => f i.succ)
    return Fin.cases x xs

def Evidence.build (env : Given F Γ) : {g : Goal n} → Evidence F g → Option (Term F Γ g.dict)
  | _, .need p => env p
  | _, .use r σ eq cs => (collect fun i => (cs i).build env).map (r.call σ eq)

/-- Failure to supply an abstract prerequisite does not cause backtracking. -/
def synth (rs : List (Entry F)) (depth : Nat) (env : Given F Γ) (g : Goal n) :
    Option (Term F Γ g.dict) :=
  match resolve rs depth g with
  | .found p => p.build env
  | .missing | .exhausted => none

end Silmaril.Logic.Lem.Classes
