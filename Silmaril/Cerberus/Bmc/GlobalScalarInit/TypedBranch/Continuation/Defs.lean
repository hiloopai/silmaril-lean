module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

open Core CoreAdapter Preexec

/-- Facts from one expanded invocation and one valuation. Paths are effect
child paths; the expansion of a `save` or `run` is visited at child 0. A
`run` child is virtual, not a leaf of the original syntax. `inline` is keyed
by the occurrence UID, not by the saved label or the action ID. -/
structure Scope where
  uid : Path → Option Nat
  inline : Nat → Option Body
  emitted : Nat → Option ActionId
  condition : Path → Pexpr Codec.wireModel BaseType Sym → Option Bool

def Scope.expansion (s : Scope) (p : Path) : Option Body := (s.uid p).bind s.inline

def Scope.leaf (s : Scope) (p : Path) : Option ActionId := (s.uid p).bind s.emitted

structure Eval where
  actions : List (ActionId × Bool)
  drop : Bool
  deriving DecidableEq

def Eval.guard (b : Bool) (e : Eval) : List (ActionId × Bool) :=
  e.actions.map fun (id,g) => (id,b && g)

def Eval.seq (l r : Eval) : Eval := ⟨l.actions ++ r.guard (!l.drop), l.drop || r.drop⟩
def Eval.branch (b : Bool) (l r : Eval) : Eval :=
  ⟨l.guard b ++ r.guard (!b), (b && l.drop) || (!b && r.drop)⟩

/-- Evaluated `do_actions_e`/`BmcDropCont` clauses on the scalar serial
fragment. The right side of a sequence and both branch arms are visited
before masking, including inactive actions. A run traverses its expansion
but drops its own continuation, irrespective of the expansion's drop bit.
`case`/`nd` are admitted only when all child results are silent and
non-dropping; their evaluated guards cannot affect either result. -/
def eval (s : Scope) : Nat → Path → Body → Option Eval
  | 0, _, _ => none
  | n+1, p, .mk _ e => do
    match e with
    | .pure _ => return ⟨[],false⟩
    | .action _ => return ⟨[(← s.leaf p,true)],false⟩
    | .bound b | .let_ _ _ b => eval s n (child p 0) b
    | .sseq _ l r | .wseq _ l r =>
      return (← eval s n (child p 0) l).seq (← eval s n (child p 1) r)
    | .if_ c l r =>
      return Eval.branch (← s.condition p c) (← eval s n (child p 0) l) (← eval s n (child p 1) r)
    | .save .. => eval s n (child p 0) (← s.expansion p)
    | .run .. => return { (← eval s n (child p 0) (← s.expansion p)) with drop := true }
    | .unseq bs =>
      let rs ← bs.zipIdx.mapM fun (b,i) => eval s n (child p i) b
      return ⟨rs.flatMap Eval.actions, rs.any Eval.drop⟩
    | .case_ _ bs => do
      let rs ← bs.zipIdx.mapM fun ((_,b),i) => eval s n (child p i) b
      if rs.all (fun r => r.actions.isEmpty && !r.drop) then some ⟨[],false⟩ else none
    | .nd bs => do
      let rs ← bs.zipIdx.mapM fun (b,i) => eval s n (child p i) b
      if rs.all (fun r => r.actions.isEmpty && !r.drop) then some ⟨[],false⟩ else none
    | _ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation
