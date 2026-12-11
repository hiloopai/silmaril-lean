module

public import Silmaril.Logic.Lem.CrossTarget.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Comparing actual Lem terms over a common carrier interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound
open Core Elaboration

variable {l r : World} {types : l.types = r.types}

/-- One pair of symbols with equal interpretations at the *whole* scheme. -/
structure Pair (l r : World) where
  scheme : Scheme
  left : l.frag.Const scheme
  right : r.frag.Const scheme
  agrees : HEq (l.runtime scheme left) (r.runtime scheme right)

/-- Renaming requires exact left identity even for a definition found by key. -/
def Pair.image? (p : Pair l r) (s : Scheme) (c : l.frag.Const s) :
    Option {b : r.frag.Const s // HEq (l.runtime s c) (r.runtime s b)} := do
  if h : p.scheme = s then
    let ⟨eq⟩ ← l.symbolEq s c (h ▸ p.left)
    return ⟨h ▸ p.right, by cases h; cases eq; exact p.agrees⟩
  else none

/-- Map into a sum. An unmatched symbol stays on the left and cannot
compare equal to any symbol from the right. -/
def rename (pairs : List (Pair l r)) : Hom l.frag (l.frag.sum r.frag) := fun s c =>
  match pairs.findSome? (fun p => p.image? s c) with
  | some b => .inr b.val
  | none => .inl c

variable {w : World} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Keep a selected operation intact while unfolding its caller. A key
can only suppress a rewrite. The remaining rewrites still check symbol
identity and carry their runtime equations. -/
def savedExcept (w : World) (keep : List Key) : Directives.Inline.Rules w.frag :=
  fun s c =>
    let skip := !keep.isEmpty && match w.observe s c with
      | .definition k => keep.contains k
      | _ => false
    if skip then none else Recursion.Ranked.savedRules w s c

/-- Inspect only certified expansions in the designated runtime. At zero
passes contract head beta redexes without unfolding any definitions. -/
def expand (w : World) (t : Term w.frag Γ a) (passes : Nat) (keep : List Key := []) : Term w.frag Γ a :=
  match passes with
  | 0 => Directives.Linker.beta t
  | k + 1 => expand w (Directives.Inline.expand (savedExcept w keep).templates t) k keep

/-- Equality at every common assignment, including free dictionaries. -/
def Agree (types : l.types = r.types) (x : Term l.frag Γ a) (y : Term r.frag Γ a) : Prop :=
  letI := l.types
  ∀ δ ρ, x.eval l.runtime δ ρ = y.eval (r.runtimeAt types.symm) δ ρ

/-- Preserve the type arity even for a phantom parameter and record
every local type, including hidden dictionary arguments. -/
def telescope {F : Fragment} (s : Sentence F) : Σ n, List (Ty n) :=
  ⟨s.params, List.ofFn s.ctx⟩

def binders (a : Obligation l) := (a.body.params, a.body.locals, telescope a.body.sentence)

def CommonContext {F G : Fragment} (p : Sentence F) (q : Sentence G) : Prop :=
  ∃ (n d : Nat) (Γ : Ctx n d) (x : Term F Γ .bool) (y : Term G Γ .bool),
    p = x.close ∧ q = y.close

/-- One-sided labels are allowed. Neither side may shadow a label. -/
def MatchBinders (xs : List (Obligation l)) (ys : List (Obligation r)) : Prop :=
  (xs.map (·.key)).Nodup ∧ (ys.map (·.key)).Nodup ∧
    ∀ a ∈ xs, ∀ b ∈ ys, a.key = b.key → binders a = binders b

/-- Identical parameter and local contexts, with pointwise equal matrices. -/
inductive Aligned (types : l.types = r.types) : Sentence l.frag → Sentence r.frag → Prop
  | intro {n d : Nat} {Γ : Ctx n d} {x : Term l.frag Γ .bool} {y : Term r.frag Γ .bool} :
      Agree types x y → Aligned types x.close y.close

/-- Both lookups are over the full list, including nonexecutable lemmas. -/
structure Named {ss : Sources} {manual : Bool} (b : Linked ss manual)
    (types : (world b.hol).types = (world b.isa).types) (key : Key) where
  hol : Shallow.NamedObligation b.hol.development key
  isa : Shallow.NamedObligation b.isa.development key
  aligned : Aligned types hol.claim.sentence isa.claim.sentence

end Silmaril.Logic.Lem.CrossTarget.Compound
