module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Adequacy.Thms
public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms
public import Iris.Instances.Lib.NaInvariants

/-!
The direct entry of [POPL 2018 Theorem 7.2](https://doi.org/10.1145/3158154),
specialized to the empty external lifetime context of frozen
[`typing/soundness.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v).
The ghost resource bundle follows its `typePreG` and `typeΣ` and
[`type.v:9–14`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L9-14).

The semantic premise unfolds the nullary case of
[`function.v:23–31,143–145`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L23-31)
and the empty-external-context instance of
[`programs.v:11–15,49–54,81–88`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L81-88).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.Algebra Iris.BI Iris.Std Auth Lifetime

/-- The lifetime, non-atomic invariant and fractional borrow functors of the typing model.
The fractional borrow functor has no name to allocate at entry. -/
class TypeResources (GF : BundledGFunctors) extends BoxG GF, NaInvG GF where
  atomic : ElemG GF (constOF (Auth AtomicMap))
  intersections : ElemG GF (constOF (Auth IntersectionGhostMap))
  borrows : ElemG GF (constOF (Auth BorrowGhostMap))
  counts : ElemG GF (constOF (Auth Nat))
  inheritance : ElemG GF (constOF (Auth InheritanceGhost))
  fractions : ElemG GF (constOF Qp)

attribute [reducible, instance] TypeResources.atomic TypeResources.intersections
  TypeResources.borrows TypeResources.counts TypeResources.inheritance TypeResources.fractions

class TypePreG (GF : BundledGFunctors) extends LRustPreG GF, TypeResources GF

/-- Typing after heap and lifetime initialization. The thread's non-atomic invariant
pool token is owned separately by that thread. -/
class TypeG (GF : BundledGFunctors) extends LRustG GF, TypeResources GF where
  atomicName : GName
  intersectionName : GName

/-- Extend an allocated λRust heap model with the recursive lifetime registry. -/
@[instance_reducible] def TypeG.withLifetimes {GF : BundledGFunctors} [LRustG GF] [TypeResources GF]
    (atomicName intersectionName : GName) : TypeG GF where
  toLRustG := inferInstance
  toTypeResources := inferInstance
  atomicName := atomicName
  intersectionName := intersectionName

/-- The closed bundle keeps the heap/invariant functors at the indices of `LRustGF`. -/
noncomputable def typeSigma : BundledGFunctors
  | 6 => ⟨BoxF⟩
  | 7 => ⟨constOF (Auth AtomicMap)⟩
  | 8 => ⟨constOF (Auth IntersectionGhostMap)⟩
  | 9 => ⟨constOF (Auth BorrowGhostMap)⟩
  | 10 => ⟨constOF (Auth Nat)⟩
  | 11 => ⟨constOF (Auth InheritanceGhost)⟩
  | 12 => ⟨NaInvF⟩
  | 13 => ⟨constOF Qp⟩
  | n => LRustGF n

instance : TypePreG typeSigma where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3
  cells := by exists 4
  blocks := by exists 5
  toBoxG := { elemG := by exists 6 }
  atomic := by exists 7
  intersections := by exists 8
  borrows := by exists 9
  counts := by exists 10
  inheritance := by exists 11
  toNaInvG := ⟨by exists 12⟩
  fractions := by exists 13

/-- The source's closed unary lambda `λ: [<>], #☠`. -/
def exitCont : Value := .recursive .anon [.anon] (.lit .poison) rfl

def entry (main : Value) : Expr := .app main.toExpr [exitCont.toExpr]

/-- Close the unary recursive body with its own function and its actual argument. -/
def unaryBody (self param : Binder) (body : Expr) (arg : Value) : Expr :=
  Expr.substBinder self (.recursive self [param] body) (Expr.substBinder param arg.toExpr body)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

noncomputable def lftCtx : IProp GF := recursive_lifetime_ctx G.atomicName G.intersectionName

instance : Persistent (lftCtx (GF := GF)) :=
  recursive_lifetime_ctx_persistent G.atomicName G.intersectionName

/-- The interpretation of a local lifetime entry `κ ⊑ₗ parents`, including its
boxed ending wand. The empty parent list intersects to `static`. -/
noncomputable def localLifetime (κ : Lft) (parents : List Lft) : IProp GF :=
  iprop(∃ fresh : Lft, ⌜κ = lft_intersect (parents.foldr lft_intersect static) fresh⌝ ∗
    lft_tok G.atomicName 1 fresh ∗
    □ (lft_tok G.atomicName 1 fresh ={↑lftN}[∅]▷=∗ lft_dead G.atomicName fresh))

/-- The local lifetime context at full fraction. -/
noncomputable def localCtx : List (Lft × List Lft) → IProp GF
  | [] => iprop(True)
  | (κ, parents) :: rest => iprop(localLifetime κ parents ∗ localCtx rest)

/-- Ownership of a singleton value at `box unit`. It must be a location.
The owned value vector of unit is empty, with empty points-to and no freeability
obligation (`product.v` and `own.v`). -/
def boxUnitOwn (v : Value) : IProp GF :=
  iprop(⌜∃ l : Operational.Location, v = Value.lit (.loc l)⌝)

/-- The singleton continuation context from the nullary `fn` interpretation.
The source vector of length one is represented by its sole element. Its type
context is the single already-evaluated path at `box unit`. -/
noncomputable def mainCont (κ : Lft) (k : Value) (tid : NaInvPoolName) : IProp GF :=
  iprop(∀ arg : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(κ, [])] -∗
    boxUnitOwn arg -∗ WP (Expr.app k.toExpr [arg.toExpr]) {{ _v, ⌜True⌝ }})

/-- The `typed_body` of the source `main_type`. The external lifetime context and
the argument type context are empty. -/
noncomputable def mainBody (κ : Lft) (k : Value) (body : Expr) : IProp GF :=
  iprop(∀ tid : NaInvPoolName, lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗
    localCtx [(κ, [])] -∗ mainCont κ k tid -∗ WP body {{ _v, ⌜True⌝ }})

/-- Ownership at `fn(∅) → unit`. The closure binds self and the return continuation.
The later guards the boxed body contract for every call lifetime and continuation.
The substitutions follow the right fold of `subst_v`. -/
noncomputable def mainOwn (main : Value) : IProp GF :=
  iprop(∃ (self ret : Binder) (body : Expr) (closed : body.Closed (Binder.names [self, ret])),
    ⌜main = Value.recursive self [ret] body closed⌝ ∗
      ▷ ∀ (κ : Lft) (k : Value), □ mainBody κ k
        (unaryBody self ret body k))

/-- The empty-external-context instance of source `typed_val main main_type`,
still quantified over local contexts. It types the closed value as an instruction
with empty input type context. The result gives back the thread token and local
context, and owns the resulting value at `main_type`. -/
def TypedMain (main : Value) : Prop :=
  ∀ L : List (Lft × List Lft),
    ⊢ ∀ tid : NaInvPoolName, lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP main.toExpr {{ v, NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗ mainOwn v }}

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
