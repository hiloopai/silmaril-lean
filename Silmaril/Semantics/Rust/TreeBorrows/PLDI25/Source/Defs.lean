module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Defs

/-!
# Primitive steps at PLDI 2025 Example 19's Copy and Let sites

The language uses the sparse model's numeric tags and scalar values in the whole
`lang_base.v:expr` grammar. Context items follow `expr_semantics.v:ectx_item`.
The primitive-step constructor follows `simulation/language.v:prim_step` using
`lang.v:base_step` as its head relation. For the head rules away from Copy and Let
we retain the source patterns of `pure_expr_step` and `mem_expr_step`, which
suffice to invert a step at the sites in the example.

Source references are to the [Zenodo artifact](https://zenodo.org/records/15002703)
pinned in `PLDI25.Defs`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source

abbrev Expr := PLDI25.Expr Sparse.Value Sparse.Place
abbrev Result := PLDI25.Result Sparse.Value Sparse.Place

/-- Evaluation order is right to left where there are two operands.
A left-hole frame stores a result on its right. -/
inductive Frame where
  | callL (arg : Result)
  | callR (fn : Expr)
  | endCall
  | binOpL (op : BinOp) (right : Result)
  | binOpR (op : BinOp) (left : Expr)
  | projL (index : Result)
  | projR (value : Expr)
  | concL (right : Result)
  | concR (left : Expr)
  | copy
  | writeL (value : Result)
  | writeR (place : Expr)
  | free
  | deref (size : Nat)
  | ref
  | retagL (call : Result) (kind : PointerKind) (im : Bool) (size : Nat) (rk : RetagKind)
  | retagR (pointer : Expr) (kind : PointerKind) (im : Bool) (size : Nat) (rk : RetagKind)
  | letRhs (binder : Option String) (body : Expr)
  | caseScrutinee (branches : List Expr)

@[expose] def Frame.fill : Frame → Expr → Expr
  | .callL arg, e => .call e arg.toExpr
  | .callR fn, e => .call fn e
  | .endCall, e => .endCall e
  | .binOpL op r, e => .binOp op e r.toExpr
  | .binOpR op l, e => .binOp op l e
  | .projL i, e => .proj e i.toExpr
  | .projR v, e => .proj v e
  | .concL r, e => .conc e r.toExpr
  | .concR l, e => .conc l e
  | .copy, e => .copy e
  | .writeL v, e => .write e v.toExpr
  | .writeR p, e => .write p e
  | .free, e => .free e
  | .deref size, e => .deref e size
  | .ref, e => .ref e
  | .retagL c k im sz rk, e => .retag e c.toExpr k im sz rk
  | .retagR p k im sz rk, e => .retag p e k im sz rk
  | .letRhs x body, e => .letE x e body
  | .caseScrutinee branches, e => .caseE e branches

/-- Frames are ordered from the hole outwards, as in `expr_semantics.v:fill`. -/
@[expose] def fill (frames : List Frame) (e : Expr) : Expr :=
  frames.foldl (fun expr frame => frame.fill expr) e

/-- Source patterns of every pure/memory head rule other than `LetPS` and
`CopyBS`. Semantic premises such as a function lookup, a defined index, or
a successful write are erased. -/
inductive RemainingHead : Expr → Prop where
  | binOp (op : BinOp) (a b : Sparse.Scalar) : RemainingHead (.binOp op (.val [a]) (.val [b]))
  | proj (v : Sparse.Value) (i : Int) : RemainingHead (.proj (.val v) (.val [.integer i]))
  | conc (a b : Sparse.Value) : RemainingHead (.conc (.val a) (.val b))
  | ref (p : Sparse.Place) : RemainingHead (.ref (.place p))
  | deref (loc : Location) (tag : Sparse.NumericTag) (size : Nat) :
      RemainingHead (.deref (.val [.pointer loc tag]) size)
  | caseE (i : Int) (branches : List Expr) : RemainingHead (.caseE (.val [.integer i]) branches)
  | call (fn : String) (arg : Result) : RemainingHead (.call (.val [.function fn]) arg.toExpr)
  | whileE (test body : Expr) : RemainingHead (.whileE test body)
  | fork (body : Expr) : RemainingHead (.fork body)
  | initCall : RemainingHead .initCall
  | endCall (call : CallId) : RemainingHead (.endCall (.val [.callId call]))
  | write (p : Sparse.Place) (v : Sparse.Value) : RemainingHead (.write (.place p) (.val v))
  | alloc (size : Nat) : RemainingHead (.alloc size)
  | free (p : Sparse.Place) : RemainingHead (.free (.place p))
  | retag (loc : Location) (tag : Sparse.NumericTag) (call : CallId)
      (kind : PointerKind) (im : Bool) (size : Nat) (rk : RetagKind) :
      RemainingHead (.retag (.val [.pointer loc tag]) (.val [.callId call]) kind im size rk)

abbrev HeadRelation := Expr → Sparse.State → Expr → Sparse.State → List Expr → Prop

/-- The recursive heap read of `expr_semantics.v:read_mem`. The recursion reads
the suffix first and still returns scalars in increasing address order. -/
@[expose] def readMem (heap : Sparse.Heap) (block : Block) : Int → Nat → Option Sparse.Value
  | _, 0 => some []
  | off, size + 1 => do
    let tail ← readMem heap block (off + 1) size
    let scalar ← heap (block, off)
    pure (scalar :: tail)

/-- The head reductions obtained by combining `CopyBS` with `CopyIS` or
`ZeroCopyIS`, and the pure `LetPS` reduction. -/
inductive CopyBindHead : HeadRelation where
  | copyPositive {p v s blocks} : p.size ≠ 0 →
      readMem s.heap p.location.1 p.location.2 p.size = some v →
      s.blocks.read s.calls p = some blocks →
      CopyBindHead (.copy (.place p)) s (.val v) { s with blocks } []
  | copyZero {p v s} : p.size = 0 →
      readMem s.heap p.location.1 p.location.2 p.size = some v →
      CopyBindHead (.copy (.place p)) s (.val v) s []
  | bind {x rhs body s r} : rhs.toResult = some r →
      CopyBindHead (.letE x rhs body) s (body.bindResult x r) s []

/-- An upper bound from the erased source patterns of the remaining head rules. -/
@[expose] def HeadEnvelope : HeadRelation :=
  fun e s e' next spawned => CopyBindHead e s e' next spawned ∨ RemainingHead e

/-- Head-rule correspondence sufficient for this example. The lower bound supplies
the checked rules and the upper bound records their inversion plus the source
patterns for all remaining head rules. Both bounds are on head steps alone. -/
structure HeadBounds (head : HeadRelation) : Prop where
  includes : ∀ {e s e' next spawned}, CopyBindHead e s e' next spawned → head e s e' next spawned
  invert : ∀ {e s e' next spawned}, head e s e' next spawned → HeadEnvelope e s e' next spawned

/-- A single head step under one common evaluation context. The context does
not wrap the spawned threads. -/
@[expose] def PrimStep (head : HeadRelation) : HeadRelation :=
  fun e s e' next spawned =>
    ∃ frames redex reduct, e = fill frames redex ∧ e' = fill frames reduct ∧
      head redex s reduct next spawned

/-- `equivalence_def.v:nsteps` counts exact steps and requires an empty spawned
thread list at each step. -/
@[expose] def Steps (head : HeadRelation) : Nat → Expr → Sparse.State → Expr → Sparse.State → Prop
  | 0, e, s, last, final => e = last ∧ s = final
  | n + 1, e, s, last, final =>
    ∃ e' next, PrimStep head e s e' next [] ∧ Steps head n e' next last final

inductive NoTerminationWithin (head : HeadRelation) : Expr → Sparse.State → Nat → Prop where
  | zero {e s} : NoTerminationWithin head e s 0
  | succ {e s n} : e.toResult = none →
      (∀ e' next, PrimStep head e s e' next [] → NoTerminationWithin head e' next n) →
      NoTerminationWithin head e s (n + 1)

@[expose] def adjacentReads (x y : String) (a b : Sparse.Place) (body : Expr) : Expr :=
  .letE (some x) (.copy (.place a)) (.letE (some y) (.copy (.place b)) body)

/-- `defs.v:root_invariant` tests explicit entries, including the allowed explicit
lazy Disabled entry at an absent heap cell. Root metadata is in `Sparse.State.Valid`. -/
@[expose] def rootHeap (s : Sparse.State) (b : Block) (root : Sparse.Item) : Prop :=
  ∀ off, match root.entries off with
  | some ⟨.initialized, .active⟩ => s.heap (b, off) ≠ none
  | some ⟨.lazy, .disabled⟩ | none => s.heap (b, off) = none
  | _ => False

/-- `bor_lemmas.v:every_child` includes the node itself as well as strict descendants. -/
@[expose] def childOrSelf (parent child : Sparse.Item) : Prop :=
  parent = child ∨ parent.info.tag ∈ child.info.ancestors

@[expose] def activeOrProtectedInit (calls : List CallId) (item : Sparse.Item) (off : Int) : Prop :=
  let p := item.effective off
  p.permission = .active ∨
    (protectorActive calls item.info.protector = true ∨ p.permission = .frozen ∨
      p.permission = .reserved false ∨ p.permission = .reserved true) ∧ p.init = .initialized

/-- The clauses of `defs.v:state_wf` in the flat sparse representation. Finite
support, positive blocks and realized ancestry also constrain that representation. -/
structure StateWF (s : Sparse.State) : Prop extends Sparse.State.Valid s where
  roots : ∀ b tree, s.blocks b = some tree → ∀ root ∈ tree,
    root.info.ancestors = [] → rootHeap s b root
  moreInit : ∀ b tree, s.blocks b = some tree → ∀ parent ∈ tree, ∀ child ∈ tree,
    childOrSelf parent child → ∀ off,
    (child.effective off).init = .initialized → (parent.effective off).init = .initialized
  moreActive : ∀ b tree, s.blocks b = some tree → ∀ parent ∈ tree, ∀ child ∈ tree,
    childOrSelf parent child → ∀ off,
    (child.effective off).permission = .active → (parent.effective off).permission = .active
  protectedParents : ∀ b tree, s.blocks b = some tree → ∀ parent ∈ tree, ∀ child ∈ tree,
    childOrSelf parent child → ∀ off, (child.effective off).init = .initialized →
    protectorActive s.calls child.info.protector = true →
    (parent.effective off).permission ≠ .disabled
  noActiveCousins : ∀ b tree, s.blocks b = some tree → ∀ first ∈ tree, ∀ second ∈ tree,
    accessRelation first.info.path second.info.path = .cousin → ∀ off,
    activeOrProtectedInit s.calls first off → (second.effective off).permission ≠ .active

/-- The observations in `equivalence_def.v:eventually_equal` at a specified bound. -/
@[expose] def EventuallyEqualAt (head : HeadRelation) (a b : Expr) (n : Nat) : Prop :=
  ∀ s, StateWF s → NoTerminationWithin head a s n ∧ NoTerminationWithin head b s n ∧
    ∀ last final, Steps head n a s last final ↔ Steps head n b s last final

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source
