module

public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Source pattern declarations and simultaneous binding semantics -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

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

/-- Follow explicit arrow domains through function parameters and function
arms. Decline to infer grouping from a type alias or from a Core product. -/
def checkParameterShape : Nat → Surface.Ty → Surface.Expr → Check Unit
  | 0, _, e => reject e.span "pattern check depth exhausted"
  | k+1, ty, e =>
    match ty.val, e.val with
    | .paren t, _ => checkParameterShape k t e
    | _, .paren u | _, .block u | _, .typed u _ => checkParameterShape k ty u
    | .arrow a b, .lambda (p :: qs) body => do
      checkPatternType p a
      checkParameterShape k b (curry qs body)
    | .arrow a b, .cases none rows => do
      for (p, rhs) in rows do
        checkPatternType p a
        checkParameterShape k b rhs
    | _, _ => .ok ()

/-- An ordinary named job keeps its usual installer. Check only the
source grouping retained by a pending signature before handing it on. -/
def plan (_ : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match lhs? s.visible d.val with
  | some (p, _) => some (.ok {values := names s.visible p})
  | none => do
    let .value (.plain _ b) := d.val | none
    let (x, rhs) ← bindingRhs b
    let ty ← s.pendingTypes.lookup x.val
    match checkParameterShape (ty.span.stop.offset + d.span.stop.offset + 1) ty rhs with
    | .error err => some (.error err)
    | .ok () => none

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F} {n : Nat} {a : Ty n}

/-- The same relation as in a match, starting with no local bindings. -/
def Total (p : Pat M a) : Prop :=
  ∀ δ x, ∃ σ, p.Matches δ x [] (fun i => i.elim0) σ

/-- The original initializer, before adding any of the fresh binders.
A different input of the very same type need not match. -/
def Hits (p : Pat M a) (u : Closed F a) : Prop :=
  ∀ δ, ∃ σ, p.Matches δ (u.value M δ) [] (fun i => i.elim0) σ

/-- For a single row the empty conjunction certifies that every input matches. -/
def total? (p : Pat M a) : Bool :=
  p.irrefutable || decide (p.cube = some [])

def publication (p : Pat M a) : Publication := {values := (p.scope []).map Prod.fst}

def key (s : Scope) (l : Locals n) (i : Fin l.length) : Key := s.key l[i].1

abbrev scheme (l : Locals n) (i : Fin l.length) : Scheme := ⟨n, l.ctx i⟩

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
def Destructures {ps : List String} (R : Resolver M ps.length) (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr)
    (pub : Publication) (v : Frame) (prem : Premise F ps) : Prop :=
  ∃ hd : v.types = I, ∃ (a : Ty ps.length) (p : Pat M a) (hp : p.Linear) (u : Closed F a),
    R.resolve [] src a = .ok ⟨p, hp⟩ ∧ TupleArity.Consistent (TupleArity.ofPattern src) ∧
      Hits p u ∧ pub = publication p ∧
      prem = child (ps := ps) [] rhs u ∧ Binds v hd s p u

end Silmaril.Logic.Lem.Pattern.Linker
