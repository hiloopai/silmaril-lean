module

public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Source pattern declarations and simultaneous binding semantics -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

/-- Discover names for the lexical pass, last binder first. The installation
pass compares the entire publication with the typed pattern scope. -/
def names (ns : Namespace) (pat : Surface.Pattern) : List String :=
  match pat with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .alias p x⟩ => x.val :: names ns p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => names ns p
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app id []⟩ =>
    if id.rest.isEmpty && (ns.constructorAt (components id)).isNone then [id.root.val] else []
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩ | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ =>
    (ps.map (names ns)).reverse.flatten
  | ⟨_, .cons h t⟩ => names ns t ++ names ns h
  | ⟨_, .record fields⟩ => (fields.map fun f => names ns f.2).reverse.flatten
termination_by sizeOf pat
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fields›; cases f; simp_all; omega

/-- Only nonrecursive destructuring jobs. Named definitions retain the
standard signature and generalization paths. -/
def lhs? (ns : Namespace) : Surface.DeclNode → Option (Surface.Pattern × Surface.Expr)
  | .value (.plain _ b) =>
    let rhs := Elaboration.annotate b.annotation b.body
    match b.head with
    | .value p => if needsPattern ns p then some (p, rhs) else none
    | .function x ps =>
      if (ns.constructorAt [x.val]).isSome then some (⟨x.span, .app ⟨x, []⟩ ps⟩, rhs) else none
  | _ => none

def plan (_ : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  (lhs? s.visible d.val).map fun (p, _) => .ok {values := names s.visible p}

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {a : Ty 0}

/-- The same relation as in a match, starting with no local bindings. -/
def Total (p : Pat M a) : Prop :=
  ∀ δ x, ∃ σ, p.Matches δ x [] (fun i => i.elim0) σ

/-- For a single row the empty conjunction certifies that every input matches. -/
def total? (p : Pat M a) : Bool :=
  p.irrefutable || decide (p.cube = some [])

def publication (p : Pat M a) : Publication := {values := (p.scope []).map Prod.fst}

def key (s : Scope) (l : Locals 0) (i : Fin l.length) : Key := s.key l[i].1

abbrev scheme (l : Locals 0) (i : Fin l.length) : Scheme := ⟨0, l.ctx i⟩

def project (p : Pat M a) (u : Closed F a) (i : Fin (p.scope []).length) :
    Body F (scheme (p.scope []) i) :=
  p.feed u (p.close [] (.var i))

/-- A fresh canonical symbol denotes this body at every type assignment. -/
def Export (v : Frame) (hd : v.types = I) (k : Key) {s : Scheme} (u : Body F s) (M : @Model I F) :=
  ∃ c : v.frag.Const s, v.lookup k = some ⟨s, c⟩ ∧ ∀ δ, v.runtimeAt hd s c δ = u.value M δ

/-- Every published symbol has the value of its binder in a *single*
relational match of the preceding world's RHS. -/
def Binds (v : Frame) (hd : v.types = I) (s : Scope) (p : Pat M a) (u : Closed F a) : Prop :=
  let l := p.scope []
  ∀ δ, ∃ σ, p.Matches δ (u.value M δ) [] (fun i => i.elim0) σ ∧
    ∀ i, ∃ c : v.frag.Const (scheme l i), v.lookup (key s l i) = some ⟨_, c⟩ ∧
      v.runtimeAt hd _ c δ = σ i

/-- The only premise is the original annotated RHS, in the preceding scope.
All and only the typed binders are advertised, and each denotes its matched value. -/
def Destructures (R : Resolver M 0) (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr)
    (pub : Publication) (v : Frame) (prem : Premise F []) : Prop :=
  ∃ hd : v.types = I, ∃ (a : Ty 0) (p : Pat M a) (hp : p.Linear) (u : Closed F a),
    R.resolve [] src a = .ok ⟨p, hp⟩ ∧ Total p ∧ pub = publication p ∧
      prem = child (ps := []) [] rhs u ∧ Binds v hd s p u

end Silmaril.Logic.Lem.Pattern.Linker
