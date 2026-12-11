module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Targets
public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Thms

/-! # The lexical clauses of a curried list group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core Elaboration
open Source (Binding)
open Recursion.Clauses.Written (Lexicon Meanings Assumptions)

def names (bs : List Binding) := (bs.map Source.name).eraseDups

def clauses (bs : List Binding) (x : String) :=
  bs.filter fun b => Source.name b == x

/-- Leave unary groups and singleton matches to their ordinary rules. -/
def curried (b : Binding) : Bool := b.head matches .function _ (_ :: _ :: _)

def multiple (bs : List Binding) : Prop := 1 < bs.length ∧ bs.any curried = true

instance (bs) : Decidable (multiple bs) := by unfold multiple; infer_instance

variable {w : World} {s : Scope} {t : Surface.Target} {bs : List Binding} {ps : List String}

/-- Partition the actual formals at the selected column. Other binders
can have different spellings in different rows. -/
structure Head (s : Scope) (peers : List String) (src : Binding) (col : Nat) where
  pre : List Surface.Pattern
  pat : Surface.Pattern
  post : List Surface.Pattern
  original : ∃ x, src.head = .function x (pre ++ pat :: post)
  index : pre.length = col
  simple : ∀ q ∈ pre ++ post, (Elaboration.simple q).isSome
  distinct : ((pre ++ post).filterMap binder ++ peers).Nodup
  binders : ∀ x ∈ (pre ++ post).filterMap binder ++ peers, s.visible.constructorAt [x] = none

def Head.rhs {peers src col} (h : Head s peers src col) :=
  curry (h.pre ++ h.post) (annotate src.annotation src.body)

/-- The stable filter retains every clause of this name in original order.
The two rows are disjoint, exhaustive and have the same arity. -/
structure Pair (s : Scope) (bs : List Binding) (i : Fin (names bs).length)
    (ps : List String) (a : Ty ps.length) (col : Nat) where
  z : Binding
  c : Binding
  hd : String
  tl : String
  empty : Head s (names bs) z col
  nonempty : Head s (tl :: hd :: names bs) c col
  nil : Source.Pattern.Reads (ps := ps) s.visible empty.pat.val (.nil (a := a))
  cons : Source.Pattern.Reads (ps := ps) s.visible nonempty.pat.val (.cons (a := a) hd tl)
  arity : empty.post.length = nonempty.post.length
  order : clauses bs ((names bs).get i) = [z, c] ∨ clauses bs ((names bs).get i) = [c, z]

/-- Inspect the constructor in a *written* column. The typing
derivation in `Pair` accounts for any surrounding annotations. -/
def emptyPattern? : Surface.PatternNode → Option Bool
  | .list [] => some true
  | .cons .. => some false
  | .typed ⟨_, p⟩ _ | .paren ⟨_, p⟩ => emptyPattern? p
  | _ => none
  termination_by structural p => p

def emptyAt? (b : Binding) (col : Nat) : Option Bool := do
  let .function _ args := b.head | none
  emptyPattern? (← args[col]?).val

/-- Scan the original rows for this function at the selected list.
All other columns are irrefutable by `Head.simple`. -/
def first {α : Type} (bs : List Binding) (x : String) (col : Nat) (xs : List α) :=
  (clauses bs x).find? fun b => emptyAt? b col == some xs.isEmpty

/-- The two trees at each slot retain original binders, annotations,
imports and positions. No sibling or fresh name is a global premise. -/
structure Origin (w : World) (s : Scope) (t : Surface.Target) (bs : List Binding) where
  many : multiple bs
  plain : bs.any (Ordered.Qualified.hasSpec s) = false
  ps : List String
  distinct : ps.Nodup
  lex : Lexicon w t
  S : Signature ps.length (names bs).length
  spec : ∀ i, Specification s ((names bs).get i) ⟨ps, HigherOrder.Mutual.ctx S i⟩
  slot : ∀ i, Source.index s (names bs) (s.key ((names bs).get i)) = some i
  fresh : ∀ i, w.lookup (s.key ((names bs).get i)) = none ∧ w.familyAt (s.key ((names bs).get i)) = none
  elt : Ty ps.length
  pos : Positions S elt
  pair : ∀ i, Pair s bs i ps elt (pos i).index
  code : Branches w.frag pos
  base : ∀ i, lex.Result s ps (names bs) (HigherOrder.Mutual.ctx S) (pair i).empty.rhs.val (Ordered.weaken (code.base i))
  step : ∀ i, lex.Result s ps ((pair i).tl :: (pair i).hd :: names bs) (locals S elt) (pair i).nonempty.rhs.val (code.step i)
  smaller : code.Decreases

namespace Origin
variable (o : Origin w s t bs) {T : TypeModel} (M : Model w.frag) (m : Meanings o.lex s o.ps T)

def slots : HigherOrder.Mutual.Slots w (names bs).length :=
  ⟨fun i => s.key ((names bs).get i), o.slot, o.fresh⟩

def batch : Primitives w :=
  letI := w.types
  o.slots.batch o.S (o.code.model w.runtime) (fun [_] => o.code.model w.model)

/-- Interpret the source trees with arbitrary candidate peer values. -/
def row (δ : TyEnv o.ps.length) (f : Env δ (HigherOrder.Mutual.ctx o.S)) (i : Fin (names bs).length) :
    List (Val δ o.elt) → Val δ (o.pos i).rest
  | [] => (o.base i).tree.denote M δ (m δ) f
  | x :: xs => (o.step i).tree.denote M δ (m δ) ((f.push x).push xs)

def Equations (Y : Model o.S.fragment) : Prop :=
  ∀ δ i xs, (o.pos i).At xs (Y _ (.fn i) δ)
    ((o.pos i).ignore (o.row M m δ (fun j => Y _ (.fn j) δ) i xs))

abbrev targets (Y : Model o.S.fragment) : Prop :=
  ClosedTargets (HigherOrder.Mutual.sides (o.code.bodies w.data w.lists)) (M.sum Y)

end Origin
end Silmaril.Logic.Lem.Recursion.Spine.Mutual
