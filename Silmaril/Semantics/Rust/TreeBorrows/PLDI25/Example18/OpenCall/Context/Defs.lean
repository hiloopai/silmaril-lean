module

public import Batteries.Data.List.Basic
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context


abbrev World := Sparse.State → Sparse.State → Prop
abbrev Environment := List (String × (Source.Result × Source.Result))

/-- Free names of the existing expression syntax. Repetitions do not affect
the coverage condition. The binder scopes only over the let body. -/
@[expose] def freeNames : Source.Expr → List String
  | .var x => [x]
  | .val _ | .place _ | .initCall | .alloc _ => []
  | .endCall e | .deref e _ | .ref e | .copy e | .free e | .fork e => freeNames e
  | .call a b | .proj a b | .conc a b | .binOp _ a b | .write a b | .retag a b _ _ _ _
    | .whileE a b => freeNames a ++ freeNames b
  | .letE binder rhs body => freeNames rhs ++ (freeNames body).filter (fun x => binder != some x)
  | .caseE test arms => freeNames test ++ arms.attach.flatMap (fun arm => freeNames arm.val)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem arm.property; omega)

/-- Environments contain closed results. The first entry at a name wins.
Repeated substitution is simultaneous on free occurrences because inserted
results themselves contain no free variables. -/
@[expose] def close (entries : List (String × Source.Result)) (e : Source.Expr) : Source.Expr :=
  entries.foldl (fun body entry => body.subst entry.1 entry.2) e

@[expose] def side (pick : Source.Result × Source.Result → Source.Result) (env : Environment) :=
  env.map (fun (name, results) => (name, pick results))

@[expose] def without (binder : Option String) (env : Environment) : Environment :=
  env.filter (fun entry => binder != some entry.1)

/-- Installation replaces any old assignment to the bound name. -/
@[expose] def install (binder : Option String) (results : Source.Result × Source.Result)
    (env : Environment) : Environment :=
  without binder env ++ binder.toList.map (fun name => (name, results))

/-- Each entry supplies related closed results. All the requested free
names must be supplied by the environment. -/
structure RelatedEnv (rel : ResultRel) (names : List String) (env : Environment) : Prop where
  entries : ∀ x ∈ env, rel x.2.1 x.2.2
  covers : ∀ x ∈ names, x ∈ env.map Prod.fst

/-- Each target selection consumes one index. A source match is a finite
physical trace, with a strictly smaller rank if the trace is empty.
At a target return, the source may still have finite work to do. -/
@[expose] def MatchAt (target source : Program) (world : World) (rel : ResultRel) :
    Nat → Nat → Source.Expr → Sparse.State → Source.Expr → Sparse.State → Prop
  | 0, _, _, t, _, s => world t s
  | n + 1, rank, a, t, b, s => world t s ∧
      ((∃ v w count s', a.toResult = some v ∧
        Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr s' ∧ world t s' ∧ rel v w) ∨
        (a.toResult = none ∧
          (∃ a' t', Source.PrimStep (Entry.Scheduled.Head target) a t a' t' []) ∧
          (∀ {a' t'}, Source.PrimStep (Entry.Scheduled.Head target) a t a' t' [] →
            ∃ count rank' b' s', Source.Steps (Entry.Scheduled.Head source) count b s b' s' ∧
              (count = 0 → rank' < rank) ∧ MatchAt target source world rel n rank' a' t' b' s')))

abbrev AtAll (target source : Program) (world : World) (rel : ResultRel)
    (a : Source.Expr) (t : Sparse.State) (b : Source.Expr) (s : Sparse.State) :=
  ∃ rank : Nat, ∀ n : Nat, MatchAt target source world rel n rank a t b s

abbrev Closed (target source : Program) (world : World) (rel : ResultRel) (a b : Source.Expr) :=
  ∀ t s, world t s → AtAll target source world rel a t b s

/-- A frame may resume in a different world. The resumption receives the
inner world at the actual return boundary, after source-only completion. -/
structure FrameRuleAcross (target source : Program) (inner outer : World)
    (results observe : ResultRel) (k l : Source.Frame) : Prop where
  resume : ∀ {v w t s}, results v w → inner t s →
    ∃ a b t' s',
      Source.PrimStep (Entry.Allocation.Head target) (k.fill v.toExpr) t a t' [] ∧
      Source.PrimStep (Entry.Scheduled.Head source) (l.fill w.toExpr) s b s' [] ∧
      AtAll target source outer observe a t' b s'

abbrev FrameRule (target source : Program) (world : World) (rel : ResultRel)
    (k l : Source.Frame) : Prop :=
  FrameRuleAcross target source world world rel rel k l

/-- Open terms are tested under every related environment covering their
free names. The incoming state may specialize the world to a starting phase,
and may depend on the supplied results. The initial rank is independent of
the target step budget. -/
@[expose] def OpenFrom (target source : Program) (initial : Environment → World)
    (world : World) (rel : ResultRel) (a b : Source.Expr) : Prop :=
  ∀ env, RelatedEnv rel (freeNames a ++ freeNames b) env →
    ∀ t s, initial env t s → AtAll target source world rel (close (side Prod.fst env) a) t (close (side Prod.snd env) b) s

abbrev Open (target source : Program) (world : World) (rel : ResultRel) (a b : Source.Expr) : Prop :=
  OpenFrom target source (fun _ => world) world rel a b

/-- Closing an open evaluation frame commutes with plugging its hole.
The frame can require related assignments to its own free names and must
then dispatch related results according to the closed frame law. -/
structure OpenFrameRule (target source : Program) (world : World) (rel : ResultRel)
    (k l : Source.Frame) where
  names : List String
  targetFrame : Environment → Source.Frame
  sourceFrame : Environment → Source.Frame
  supports : ∀ a b x, x ∈ freeNames a ++ freeNames b ++ names →
    x ∈ freeNames (k.fill a) ++ freeNames (l.fill b)
  closeTarget : ∀ env a, close (side Prod.fst env) (k.fill a) =
    (targetFrame env).fill (close (side Prod.fst env) a)
  closeSource : ∀ env b, close (side Prod.snd env) (l.fill b) =
    (sourceFrame env).fill (close (side Prod.snd env) b)
  frame : ∀ env, RelatedEnv rel names env → FrameRule target source world rel (targetFrame env) (sourceFrame env)

abbrev OpenFrames (target source : Program) (world : World) (rel : ResultRel)
    (k l : List Source.Frame) : Prop :=
  List.Forall₂ (fun a b => Nonempty (OpenFrameRule target source world rel a b)) k l

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
