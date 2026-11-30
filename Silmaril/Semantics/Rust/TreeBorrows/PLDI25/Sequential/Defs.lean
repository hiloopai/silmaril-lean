module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Range.Defs

/-!
# Sequential read reordering (Tree Borrows, PLDI 2025 Example 19)

The terms follow `lang_base.v:expr`. Only the primitive rules that can be used
before the continuation of the adjacent reads are fixed here. Other outer
redexes can be interpreted by an arbitrary sequential step relation. This
isolates the inversions needed for `CopyBS`, `LetPS`, and their `prim_step`
evaluation contexts. The bounded relation in `equivalence_def.v` observes
zero spawned threads, successful reductions, and whether an expression is a
result before the bound.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

inductive BinOp where
  | add | sub | eq | lt | le | offset

/-- The grammar can carry either addressed or sparse values and places. -/
inductive Expr (V : Type := Value) (P : Type := Place) where
  | val (value : V)
  | var (name : String)
  | call (fn arg : Expr V P)
  | initCall
  | endCall (call : Expr V P)
  | proj (value index : Expr V P)
  | conc (left right : Expr V P)
  | binOp (op : BinOp) (left right : Expr V P)
  | place (address : P)
  | deref (pointer : Expr V P) (size : Nat)
  | ref (place : Expr V P)
  | copy (place : Expr V P)
  | write (place value : Expr V P)
  | alloc (size : Nat)
  | free (place : Expr V P)
  | retag (pointer call : Expr V P) (kind : PointerKind) (interiorMutable : Bool)
      (size : Nat) (retagKind : RetagKind)
  | letE (binder : Option String) (rhs body : Expr V P)
  | caseE (scrutinee : Expr V P) (branches : List (Expr V P))
  | fork (body : Expr V P)
  | whileE (test body : Expr V P)

inductive Result (V : Type := Value) (P : Type := Place) where
  | val (value : V)
  | place (address : P)

@[expose] def Result.toExpr {V P : Type} : Result V P → Expr V P
  | .val v => .val v
  | .place p => .place p

/-- Both values and places are irreducible results in the archive. -/
@[expose] def Expr.toResult {V P : Type} : Expr V P → Option (Result V P)
  | .val v => some (.val v)
  | .place p => some (.place p)
  | _ => none

/-- Substitute a closed result, with shadowing at a named let binder.
The binder scopes only over the body. -/
@[expose] def Expr.subst {V P : Type} (name : String) (value : Result V P) : Expr V P → Expr V P
  | .var x => if x = name then value.toExpr else .var x
  | .call fn arg => .call (fn.subst name value) (arg.subst name value)
  | .endCall e => .endCall (e.subst name value)
  | .proj e i => .proj (e.subst name value) (i.subst name value)
  | .conc a b => .conc (a.subst name value) (b.subst name value)
  | .binOp op a b => .binOp op (a.subst name value) (b.subst name value)
  | .deref e size => .deref (e.subst name value) size
  | .ref e => .ref (e.subst name value)
  | .copy e => .copy (e.subst name value)
  | .write e v => .write (e.subst name value) (v.subst name value)
  | .free e => .free (e.subst name value)
  | .retag e callExpr kind im size rk => .retag (e.subst name value) (callExpr.subst name value)
      kind im size rk
  | .letE binder rhs body => .letE binder (rhs.subst name value)
      (if binder = some name then body else body.subst name value)
  | .caseE e branches => .caseE (e.subst name value) (branches.map (Expr.subst name value))
  | .fork e => .fork (e.subst name value)
  | .whileE t b => .whileE (t.subst name value) (b.subst name value)
  | .val v => .val v
  | .place p => .place p
  | .initCall => .initCall
  | .alloc size => .alloc size

@[expose] def Expr.bindResult {V P : Type} (binder : Option String)
    (value : Result V P) (body : Expr V P) : Expr V P :=
  binder.elim body fun name => body.subst name value

/-- Head forms governed by the surrounding semantics cannot add reductions
at a result, copy, or let. -/
@[expose] def Expr.otherHead : Expr → Prop
  | .val _ | .place _ | .copy _ | .letE _ _ _ => False
  | _ => True

abbrev StepRelation := Expr → AddressedState → Expr → AddressedState → Prop

/-- The single-thread primitive step at the copy and let boundaries.
A fault has no successor. Let contexts evaluate only the RHS. -/
inductive Step (other : StepRelation) : StepRelation where
  | copy {p s v s'} : s.copy p = some (v, s') → Step other (.copy (.place p)) s (.val v) s'
  | copyOperand {e e' s s'} : Step other e s e' s' →
      Step other (.copy e) s (.copy e') s'
  | bind {x rhs body s r} : rhs.toResult = some r →
      Step other (.letE x rhs body) s (body.bindResult x r) s
  | letRhs {x rhs rhs' body s s'} : Step other rhs s rhs' s' →
      Step other (.letE x rhs body) s (.letE x rhs' body) s'
  | other {e e' s s'} : e.otherHead → other e s e' s' → Step other e s e' s'

/-- Exactly `n` primitive steps, as in `equivalence_def.v:nsteps`. -/
inductive Steps (step : StepRelation) : Nat → StepRelation where
  | zero {e s} : Steps step 0 e s e s
  | succ {n e s e' s' last final} :
      step e s e' s' → Steps step n e' s' last final → Steps step (n + 1) e s last final

/-- No successful trace reaches a result strictly before the bound.
A stuck non-result satisfies the condition at every positive bound. -/
inductive NoTerminationWithin (step : StepRelation) : Expr → AddressedState → Nat → Prop where
  | zero {e s} : NoTerminationWithin step e s 0
  | succ {e s n} : e.toResult = none →
      (∀ e' s', step e s e' s' → NoTerminationWithin step e' s' n) →
      NoTerminationWithin step e s (n + 1)

@[expose] def IdenticalStatesAfter (step : StepRelation) (a b : Expr)
    (state : AddressedState) (n : Nat) : Prop :=
  ∀ last final, Steps step n a state last final → Steps step n b state last final

/-- The contents of `eventually_equal` at the specified witness. -/
@[expose] def EventuallyEqualAt (step : StepRelation) (a b : Expr) (n : Nat) : Prop :=
  ∀ state, state.ReadWellFormed →
    NoTerminationWithin step a state n ∧ NoTerminationWithin step b state n ∧
      IdenticalStatesAfter step a b state n ∧ IdenticalStatesAfter step b a state n

@[expose] def EventuallyEqual (step : StepRelation) (a b : Expr) : Prop :=
  ∃ n, EventuallyEqualAt step a b n

/-- The common source/target shape in `read_reorder.v`. Flip the two binder/place
pairs to form the target. -/
@[expose] def adjacentReads (x y : String) (a b : Place) (body : Expr) : Expr :=
  .letE (some x) (.copy (.place a)) (.letE (some y) (.copy (.place b)) body)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
