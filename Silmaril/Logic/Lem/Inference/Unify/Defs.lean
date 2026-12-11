module

/-! # Equality constraints on finite first-order types -/

@[expose] public section

namespace Silmaril.Logic.Lem.Inference

/-- Only metavariables may be solved. The caller supplies resolved rigid heads
and their arities, including nullary heads for rigid type parameters. -/
inductive Mono {H : Type} (arity : H → Nat) where
  | var (x : Nat)
  | con (h : H) (args : Fin (arity h) → Mono arity)

variable {H : Type} {ar : H → Nat}

abbrev Subst (ar : H → Nat) := Nat → Mono ar

def Mono.subst (σ : Subst ar) : Mono ar → Mono ar
  | .var x => σ x
  | .con h ts => .con h fun i => (ts i).subst σ

/-- Apply the first substitution, then the second. -/
def Subst.seq (σ τ : Subst ar) : Subst ar := fun x => (σ x).subst τ

def Subst.single (x : Nat) (t : Mono ar) : Subst ar :=
  fun y => if y = x then t else .var y

def Mono.vars : Mono ar → List Nat
  | .var x => [x]
  | .con _ ts => (List.ofFn fun i => (ts i).vars).flatten

abbrev Equations (ar : H → Nat) := List (Mono ar × Mono ar)

def Solves (σ : Subst ar) (cs : Equations ar) : Prop :=
  ∀ e ∈ cs, e.1.subst σ = e.2.subst σ

/-- Every solution factors through this one, on *all* metavariables. -/
def Principal (μ : Subst ar) (cs : Equations ar) : Prop :=
  Solves μ cs ∧ ∀ σ, Solves σ cs → μ.seq σ = σ

namespace Unify

abbrev Bindings (ar : H → Nat) := List (Nat × Mono ar)

/-- Drop reflexive equations before the occurs check. -/
def orient (x : Nat) : Mono ar → Option (Bindings ar)
  | .var y => if x = y then some [] else some [(x, .var y)]
  | t@(.con ..) => if x ∈ t.vars then none else some [(x, t)]

def gather {ι : Type} (f : ι → Option (Bindings ar)) : List ι → Option (Bindings ar)
  | [] => some []
  | i :: is => do
      let bs ← f i
      let rest ← gather f is
      return bs ++ rest

variable [DecidableEq H]

/-- Decompose equal rigid heads. Each remaining equation has a variable on the left. -/
def decompose : Mono ar → Mono ar → Option (Bindings ar)
  | .var x, t => orient x t
  | t@(.con ..), .var x => orient x t
  | .con h ts, .con k us =>
      if e : h = k then
        -- Only the bound changes. Keep the index reducible for extensionally equal heads.
        gather (fun i => decompose (ts i) (us (i.cast (congrArg ar e)))) (List.finRange (ar h))
      else none

def rewriteRest (σ : Subst ar) (bs : Bindings ar) : Equations ar :=
  bs.map fun (y, u) => (σ y, u.subst σ)

/-- Each recursive call eliminates one distinct metavariable. -/
def loop (budget : Nat) (cs : Equations ar) : Option (Subst ar) := do
  let bs ← gather (fun e => decompose e.1 e.2) cs
  match bs with
  | [] => return Mono.var
  | (x, t) :: rest =>
    match budget with
    | 0 => none
    | k + 1 =>
      let s := Subst.single x t
      let μ ← loop k (rewriteRest s rest)
      return s.seq μ

/-- Keep the original argument functions of a rigid tree when it does
not contain the variable. Stacking substitutions there makes kernel
reduction expensive even for short chains of polymorphic applications. -/
def substituteOne (x : Nat) (t u : Mono ar) : Mono ar :=
  if x ∈ u.vars then u.subst (Subst.single x t) else u

/-- Compose a single binding with the solution of the remaining constraints. -/
def composeOne (x : Nat) (t : Mono ar) (μ : Subst ar) : Subst ar :=
  fun y => if y = x then t.subst μ else μ y

/-- Same decomposition, occurs check and budget as `loop`. Only the
representation of the pending trees and substitution changes. -/
def sharedLoop (budget : Nat) (cs : Equations ar) : Option (Subst ar) := do
  let bs ← gather (fun e => decompose e.1 e.2) cs
  match bs with
  | [] => return Mono.var
  | (x, t) :: rest =>
    match budget with
    | 0 => none
    | k + 1 =>
      let μ ← sharedLoop k (rest.map fun (y, u) => (Subst.single x t y, substituteOne x t u))
      return composeOne x t μ

end Unify

/-- Solve simultaneously. The internal bound counts variables, independent of
their numbering and of the size of types produced by substitution. -/
def solve [DecidableEq H] (cs : Equations ar) : Option (Subst ar) :=
  let vars := (cs.flatMap fun e => e.1.vars ++ e.2.vars).eraseDups
  Unify.sharedLoop vars.length cs

end Silmaril.Logic.Lem.Inference
