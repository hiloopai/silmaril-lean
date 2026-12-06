module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order

open Core CoreAdapter Preexec CorePreexec

/-- Scoped, serial order syntax. Grouping adds no cross edges. Only a
sequence consults its two child UIDs, after visiting both children. -/
inductive Tree where
  | silent
  | leaf (id : ActionId) (positive : Bool)
  | join (l r : Tree)
  | seq (mode : SeqMode) (leftUid rightUid : Nat) (l r : Tree)

/-- Resolve the same expanded occurrences and singleton emissions as the
guard pass. In particular a run follows its inline expansion; dropping its
continuation does not suppress order. The leaf cases exclude RMW. -/
def resolve (s : Scope) : Nat → Path → Body → Option Tree
  | 0, _, _ => none
  | n+1, p, .mk _ e => do
    match e with
    | .pure _ => return .silent
    | .action (.mk pol (.mk _ _ a)) =>
      match a with
      | .load .. | .store .. => return .leaf (← s.leaf p) (match pol with | .pos => true | .neg => false)
      | _ => none
    | .bound b | .let_ _ _ b => resolve s n (child p 0) b
    | .if_ _ l r => return .join (← resolve s n (child p 0) l) (← resolve s n (child p 1) r)
    | .sseq _ l r | .wseq _ l r =>
      let mode := match e with | .sseq .. => SeqMode.strong | _ => .weak
      let x ← resolve s n (child p 0) l
      let y ← resolve s n (child p 1) r
      return .seq mode (← s.uid (child p 0)) (← s.uid (child p 1)) x y
    | .save .. | .run .. => resolve s n (child p 0) (← s.expansion p)
    | .nd bs | .unseq bs =>
      let ts ← bs.zipIdx.mapM fun (b,i) => resolve s n (child p i) b
      return ts.foldr Tree.join .silent
    | .case_ _ bs =>
      let ts ← bs.zipIdx.mapM fun ((_,b),i) => resolve s n (child p i) b
      return ts.foldr Tree.join .silent
    | _ => none

abbrev Cache := Nat → Option (List ActionId)

structure Plan where
  ids : List ActionId
  positive : List ActionId
  po : Edges
  reads : List (Nat × List ActionId)
  deriving DecidableEq

/-- Summarize postorder map updates by the effective-positive subsequence.
When the emitted IDs are distinct, a sibling cannot change another
subtree's entries; a strong node promotes exactly its left IDs. `reads`
records the individual child-list lookups independently of the edges. -/
def Tree.plan : Tree → Plan
  | .silent => ⟨[],[],[],[]⟩
  | .leaf i pos => ⟨[i],if pos then [i] else [],[],[]⟩
  | .join l r =>
    let x := l.plan
    let y := r.plan
    ⟨x.ids ++ y.ids, x.positive ++ y.positive, x.po ++ y.po, x.reads ++ y.reads⟩
  | .seq mode lu ru l r =>
    let x := l.plan
    let y := r.plan
    let src := match mode with | .weak => x.positive | .strong => x.ids
    ⟨x.ids ++ y.ids, src ++ y.positive, cartesian src y.ids ++ x.po ++ y.po,
      x.reads ++ y.reads ++ [(lu,x.ids),(ru,y.ids)]⟩

/-- Every cache read must resolve to the ordered list from its expanded
child. Effective polarity is not read from the cached IDs. -/
def Tree.replay (t : Tree) (cache : Cache) : Option Plan :=
  let p := t.plan
  if p.ids.Nodup ∧ ∀ x ∈ p.reads, cache x.1 = some x.2 then some p else none

/-- IDs that start positive or are written positive by strong-sequence
promotion. This records writes independently of the exported subsequence. -/
def Tree.positiveWrites : Tree → List ActionId
  | .silent => []
  | .leaf i pos => if pos then [i] else []
  | .join l r | .seq .weak _ _ l r => l.positiveWrites ++ r.positiveWrites
  | .seq .strong _ _ l r => l.positiveWrites ++ r.positiveWrites ++ l.plan.ids

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order
