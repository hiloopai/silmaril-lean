module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

/-!
Syntax derivations for owning-pointer rules of the RustBelt
[appendix §1.4.5](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11).
The rules use the pinned λRust
[allocation and deletion](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-304),
[let and path](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-190),
[memcpy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-291),
[sum initialization](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L184-264),
[borrowing](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L15-24),
[unique reborrowing](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L112-121),
[blocked context extraction](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L250-275),
[unblocking](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-311),
[owned case](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L11-55),
[unique product splitting and extraction](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L248-253),
[owned product contexts](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L86-138),
[continuation-context inclusion](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L69-114),
[recursive continuation definition](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L28-43),
[nonrecursive continuation definition](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L45-59),
[capture-free function introduction and calls](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L343-439),
and [jump](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime Packed

/-- Unit has zero width, and integers and Booleans occupy one cell. Products lay out their fields adjacently, and
sums reserve a tag and space for the largest variant. -/
inductive Layout where
  | unit
  | integer
  | boolean
  | sum (variants : List Layout)
  | product (fields : List Layout)

mutual
  def Layout.width : Layout → Nat
    | .unit => 0
    | .integer | .boolean => 1
    | .sum variants => 1 + maxWidth variants
    | .product fields => totalWidth fields

  def maxWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => max ty.width (maxWidth rest)

  def totalWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => ty.width + totalWidth rest
end

/-- Arithmetic returns an integer, and signed comparison returns a Boolean. -/
def intOpLayout : IntOp → Layout
  | .plus | .minus => .integer
  | .le => .boolean

/-- A lifetime in a signature is fixed or names one of its bound indices. -/
inductive LifetimeRef (m : Nat) where
  | fixed (lifetime : Lft)
  | bound (index : Fin m)

def LifetimeRef.resolve {m : Nat} (selected : Vector Lft m) : LifetimeRef m → Lft
  | .fixed κ => κ
  | .bound i => selected[i]

/-- Boxed arguments and results. The callback parameter determines which
function types can occur in a signature. -/
inductive SignatureArgument (α Callback : Type) where
  | owned (layout : Layout)
  | unique (lifetime : α) (pointee : Layout)
  | callback (signature : Callback)

structure Signature (n : Nat) (α Callback : Type) where
  args : Vector (SignatureArgument α Callback) n
  result : SignatureArgument α Callback
  /-- In each pair, the second lifetime outlives the first. -/
  declaredOutlives : List (α × α) := []

/-- An ordered signature with fixed lifetimes or an indexed lifetime binder. -/
inductive SignatureScheme (n : Nat) (Callback : Type) where
  | fixed (signature : Signature n Lft Callback)
  | forLifetimes {m : Nat} (signature : Signature n (LifetimeRef m) Callback)

/-- Outer variables visible in a function body after installing its own binders. -/
def visibleScope (outer binders : List String) : List String :=
  outer.filter (fun name => !binders.contains name)

/-- An argument can carry a first-order function type with its own independent binder. -/
abbrev FirstOrderScheme (n : Nat) := SignatureScheme n Empty
abbrev CallbackScheme := Σ n, FirstOrderScheme n
abbrev FunctionArgument (α : Type := Lft) := SignatureArgument α CallbackScheme
abbrev FunctionSignature (n : Nat) (α : Type := Lft) := Signature n α CallbackScheme
abbrev FunctionScheme (n : Nat) := SignatureScheme n CallbackScheme

abbrev FunctionScheme.fixed {n : Nat} := @SignatureScheme.fixed n CallbackScheme
abbrev FunctionScheme.forLifetimes {n : Nat} := @SignatureScheme.forLifetimes n CallbackScheme

/-- The pointee of an owning entry. Boxed unique views and callback values each occupy one cell. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)
  | unique (lifetime : Lft) (pointee : Layout)
  | callback (signature : CallbackScheme)

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width
  | .unique .. | .callback .. => 1

def SignatureArgument.contents : FunctionArgument → Contents
  | .owned ty => .initialized ty
  | .unique κ ty => .unique κ ty
  | .callback scheme => .callback scheme

def SignatureArgument.mapLifetime {α β Callback : Type} (f : α → β) :
    SignatureArgument α Callback → SignatureArgument β Callback
  | .owned ty => .owned ty
  | .unique κ ty => .unique (f κ) ty
  | .callback scheme => .callback scheme

def SignatureArgument.lifetime {α Callback : Type} : SignatureArgument α Callback → Option α
  | .owned _ | .callback _ => none
  | .unique κ _ => some κ

def Signature.borrowLifetimes {n : Nat} {α Callback : Type} (signature : Signature n α Callback) : List α :=
  signature.args.toList.filterMap SignatureArgument.lifetime ++ signature.result.lifetime.toList

theorem FunctionSignature.result_lifetime_mem {n : Nat} {signature : FunctionSignature n}
    {L : LocalCtx} {κ : Lft} {ty : Layout} (result : signature.result = .unique κ ty)
    (borrowsLive : signature.borrowLifetimes ⊆ L.map Prod.fst) : κ ∈ L.map Prod.fst := by
  apply borrowsLive
  simp [Signature.borrowLifetimes, result, SignatureArgument.lifetime]

/-- An internally generated call lifetime absent from the caller's locals
cannot supply the borrowed result slot of `Body.letCall`. -/
theorem FunctionSignature.call_local_result_rejected {n : Nat} {signature : FunctionSignature n}
    {L : LocalCtx} {call : Lft} {ty : Layout} (fresh : call ∉ L.map Prod.fst)
    (result : signature.result = .unique call ty) :
    ¬ signature.borrowLifetimes ⊆ L.map Prod.fst :=
  fun borrowsLive => fresh (FunctionSignature.result_lifetime_mem result borrowsLive)

/-- Frozen [`FP_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L13-16)
prefixes the declared edges. Unique positions contribute fresh-call edges.
The frozen [`fn_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L40-46)
gives callback positions empty lifetime and well-formedness lists. -/
def Signature.external {n : Nat} {Callback : Type} (signature : Signature n Lft Callback)
    (call : Lft) : ExternalCtx :=
  signature.declaredOutlives ++ (Signature.borrowLifetimes signature).map (fun κ => (call, κ))

def SignatureScheme.Parameter {n : Nat} {Callback : Type} : SignatureScheme n Callback → Type
  | .fixed _ => Unit
  | .forLifetimes (m := m) _ => Vector Lft m

/-- Instantiate from the explicitly selected vector before introducing the
fresh call lifetime. Callback binders remain independent of this vector. -/
def SignatureScheme.instantiate {n : Nat} {Callback : Type} (scheme : SignatureScheme n Callback) :
    SignatureScheme.Parameter scheme → Signature n Lft Callback :=
  match scheme with
  | .fixed signature => fun _ => signature
  | .forLifetimes signature => fun selected =>
    let resolve := LifetimeRef.resolve selected
    ⟨signature.args.map (SignatureArgument.mapLifetime resolve),
      signature.result.mapLifetime resolve,
      signature.declaredOutlives.map (fun (short, long) => (resolve short, resolve long))⟩

def SignatureArgument.embed {α : Type} : SignatureArgument α Empty → FunctionArgument α
  | .owned ty => .owned ty
  | .unique κ ty => .unique κ ty
  | .callback impossible => nomatch impossible

def Signature.embed {n : Nat} {α : Type} (sig : Signature n α Empty) : FunctionSignature n α :=
  ⟨sig.args.map SignatureArgument.embed, sig.result.embed, sig.declaredOutlives⟩

/-- A first-order callback uses the same function and call syntax as other known callees. -/
def FirstOrderScheme.embed {n : Nat} : FirstOrderScheme n → FunctionScheme n
  | .fixed sig => .fixed sig.embed
  | .forLifetimes sig => .forLifetimes sig.embed

/-- Owning paths, borrowing views, blocked owners, and known functions. -/
inductive Slot where
  | whole (contents : Contents)
  | slice (allocation : Nat) (contents : Contents)
  | value (layout : Layout)
  | unique (lifetime : Lft) (layout : Layout)
  | shared (lifetime : Lft) (layout : Layout)
  | blockedBox (lifetime : Lft) (layout : Layout)
  | blockedUnique (blocker parent : Lft) (layout : Layout)
  | function {n : Nat} (scheme : FunctionScheme n)

/-- The layout of a slot. Only owning slots supply pointer freeability. -/
def Slot.contents : Slot → Contents
  | .whole ty | .slice _ ty => ty
  | .value ty | .unique _ ty | .shared _ ty | .blockedBox _ ty | .blockedUnique _ _ ty => .initialized ty
  | .function _ => .uninit 1

def Slot.allocation : Slot → Nat
  | .whole ty => ty.width
  | .slice n _ => n
  | .value ty | .unique _ ty | .shared _ ty | .blockedBox _ ty | .blockedUnique _ _ ty => ty.width
  | .function _ => 1

/-- Connect a one-cell value slot to the corresponding boxed contents. -/
inductive Boxable : Slot → Contents → Prop where
  | layout (ty : Layout) (width : ty.width = 1) : Boxable (.value ty) (.initialized ty)
  | unique (κ : Lft) (ty : Layout) : Boxable (.unique κ ty) (.unique κ ty)
  | callback (scheme : CallbackScheme) :
      Boxable (.function scheme.2.embed) (.callback scheme)

/-- Blocked entries cannot be selected by hasty extraction. -/
def Slot.isHasty : Slot → Bool
  | .blockedBox .. | .blockedUnique .. => false
  | _ => true

/-- Product splitting and owned case require an owning pointer's freeability. -/
def Slot.isOwner : Slot → Bool
  | .whole .. | .slice .. => true
  | _ => false

/-- Linear resources at CPS paths, including owners blocked at a lifetime. -/
abbrev Context := List (Expr × Slot)

def Slot.unblock (κ : Lft) : Slot → Slot
  | .blockedBox κ' ty =>
    if intersectionKey κ' = intersectionKey κ then .whole (.initialized ty) else .blockedBox κ' ty
  | .blockedUnique blocker parent ty =>
    if intersectionKey blocker = intersectionKey κ then .unique parent ty else .blockedUnique blocker parent ty
  | slot => slot

/-- Supported Send entries for detached forks. The layout grammar contains
only units, products and sums, so an initialized layout carries no local loan. -/
inductive SendSlot : Slot → Prop where
  | function {n : Nat} (scheme : FunctionScheme n) : SendSlot (.function scheme)
  | box (layout : Layout) : SendSlot (.whole (.initialized layout))

/-- Recover matching blocked entries in place. All other entries keep their paths and slots. -/
def unblockContext (κ : Lft) (T : Context) : Context :=
  T.map fun (p, slot) => (p, slot.unblock κ)

/-- A variable or a frozen constant offset of a scoped path. -/
inductive PathBound (scope : List String) : Expr → Prop where
  | var {x : String} : x ∈ scope → PathBound scope (.var x)
  | offset {p : Expr} {n : Int} :
      PathBound scope p → PathBound scope (.binOp .offset p (.lit (.int n)))

/-- Frozen prefix-sum offsets with the same allocation denominator on every slice. -/
def productParts (p : Expr) (n : Nat) : List Layout → Nat → Context
  | [], _ => []
  | ty :: rest, off => (productOffsetPath p off, .slice n (.initialized ty)) ::
      productParts p n rest (off + ty.width)

/-- Linear unique fields at the frozen prefix-sum offsets, all with the product borrow lifetime. -/
def productUniqueParts (p : Expr) (κ : Lft) : List Layout → Nat → Context
  | [], _ => []
  | ty :: rest, off => (productOffsetPath p off, .unique κ ty) ::
      productUniqueParts p κ rest (off + ty.width)

/-- A linear extraction can permute the context, project a split product
field, or join a nonempty product from its exact field places. -/
inductive Extract : Expr → Slot → Context → Context → Prop where
  | perm {p slot T rest} (take : T.Perm ((p, slot) :: rest)) (hasty : slot.isHasty := by rfl) :
      Extract p slot T rest
  | splitProduct {p q owner slot fields T frame rest}
      (layout : owner.contents = .initialized (.product fields))
      (take : T.Perm ((p, owner) :: frame))
      (field : (productParts p owner.allocation fields 0).Perm ((q, slot) :: rest))
      (owning : owner.isOwner := by rfl) :
      Extract q slot T (rest ++ frame)
  /-- Select one field of a unique product. The other field borrows remain
  linear, and the product entry is consumed. -/
  | splitUniqueProduct {p q κ ty fields T frame rest}
      (take : T.Perm ((p, .unique κ (.product fields)) :: frame))
      (field : (productUniqueParts p κ fields 0).Perm ((q, .unique κ ty) :: rest)) :
      Extract q (.unique κ ty) T (rest ++ frame)
  | mergeProduct {p owner fields T rest}
      (layout : owner.contents = .initialized (.product fields)) (nonempty : fields ≠ [])
      (take : T.Perm (productParts p owner.allocation fields 0 ++ rest))
      (owning : owner.isOwner := by rfl) :
      Extract p owner T rest

/-- Extract inputs in contract order, keeping the specified residual context.
Jumps have an empty remainder. Calls hand the remainder to the result continuation. -/
inductive ExtractInputs : Context → Context → (rest : Context := []) → Prop where
  | nil {frame} : ExtractInputs frame [] frame
  | cons {p slot T rest inputs frame} :
      Extract p slot T rest → ExtractInputs rest inputs frame → ExtractInputs T ((p, slot) :: inputs) frame
  | blocked {p κ ty T rest inputs frame} :
      T.Perm ((p, .blockedBox κ ty) :: rest) → ExtractInputs rest inputs frame →
      ExtractInputs T ((p, .blockedBox κ ty) :: inputs) frame

/-- Every argument supplies the owned slot at the same vector index. -/
def argumentContext {n : Nat} (names : Vector String n) (slots : Vector Slot n) : Context :=
  (names.zipWith (fun name slot => (Expr.var name, slot)) slots).toList

def Signature.slots {n : Nat} (signature : FunctionSignature n) : Vector Slot n :=
  signature.args.map (fun arg => .whole arg.contents)

/-- A finite liveness witness follows declared local parents and external
inclusion edges. An external edge lends from its left lifetime to its right. -/
inductive CallLifetime (L : LocalCtx) : Lft → (external : ExternalCtx := []) → Prop where
  | fromParents {κ parents external} : (κ, parents) ∈ L →
      (∀ parent ∈ parents, CallLifetime L parent external) → CallLifetime L κ external
  | fromExternal {κ target external} : (κ, target) ∈ external →
      CallLifetime L κ external → CallLifetime L target external

/-- The source slot, payload and exact returned source slot of frozen Read. -/
inductive ReadAccess (L : LocalCtx) (E : ExternalCtx) : Slot → Contents → Slot → Prop where
  | moveWhole (ty : Contents) :
      ReadAccess L E (.whole ty) ty (.whole (.uninit ty.width))
  | moveSlice (n : Nat) (ty : Contents) :
      ReadAccess L E (.slice n ty) ty (.slice n (.uninit ty.width))
  | copyWhole (ty : Layout) :
      ReadAccess L E (.whole (.initialized ty)) (.initialized ty) (.whole (.initialized ty))
  | copySlice (n : Nat) (ty : Layout) :
      ReadAccess L E (.slice n (.initialized ty)) (.initialized ty) (.slice n (.initialized ty))
  | copyUnique (κ : Lft) (ty : Layout) (live : CallLifetime L κ E) :
      ReadAccess L E (.unique κ ty) (.initialized ty) (.unique κ ty)
  | copyShared (κ : Lft) (ty : Layout) (live : CallLifetime L κ E) :
      ReadAccess L E (.shared κ ty) (.initialized ty) (.shared κ ty)

/-- The destination slot, incoming payload and exact returned slot of
frozen Write. A unique borrow retains its invariant pointee. -/
inductive WriteAccess (L : LocalCtx) (E : ExternalCtx) : Slot → Contents → Slot → Prop where
  | whole (before after : Contents) (width : before.width = after.width) :
      WriteAccess L E (.whole before) after (.whole after)
  | slice (n : Nat) (before after : Contents) (width : before.width = after.width) :
      WriteAccess L E (.slice n before) after (.slice n after)
  | unique (κ : Lft) (ty : Layout) (live : CallLifetime L κ E) :
      WriteAccess L E (.unique κ ty) (.initialized ty) (.unique κ ty)

theorem WriteAccess.shared_rejected {L : LocalCtx} {E : ExternalCtx} {κ : Lft} {layout : Layout}
    {ty : Contents} {out : Slot} : ¬ WriteAccess L E (.shared κ layout) ty out :=
  fun write => nomatch write

/-- Syntactic evidence for frozen lifetime inclusion. A local edge comes
from the shorter lifetime's declared parents. An external edge comes from
the function's lifetime constraints. -/
inductive LifetimeInclusion (L : LocalCtx) (E : ExternalCtx) : Lft → Lft → Prop where
  | refl (κ : Lft) : LifetimeInclusion L E κ κ
  | localParent {short long parents} :
      (short, parents) ∈ L → long ∈ parents → LifetimeInclusion L E short long
  | externalEdge {short long} : (short, long) ∈ E → LifetimeInclusion L E short long
  | trans {short middle long} :
      LifetimeInclusion L E short middle → LifetimeInclusion L E middle long → LifetimeInclusion L E short long

/-- Each instantiated declaration must follow from the caller's contexts. -/
def CallOutlives (L : LocalCtx) (E : ExternalCtx) (edges : ExternalCtx) : Prop :=
  ∀ edge ∈ edges, LifetimeInclusion L E edge.1 edge.2

/-- Signatures with no declared edges need no caller inclusion witnesses. -/
theorem call_outlives_nil (L : LocalCtx) (E : ExternalCtx) : CallOutlives L E [] :=
  fun _ member => nomatch member

/-- Each requested borrow follows from a lifetime loaned by the caller.
Its lender is a local, and the target can be an external lifetime. -/
def CallBorrowLifetimes (L : LocalCtx) (E : ExternalCtx) (targets : List Lft) : Prop :=
  ∀ κ ∈ targets, ∃ lender ∈ L.map Prod.fst, LifetimeInclusion L E lender κ

theorem call_borrows_from_membership {L : LocalCtx} {E : ExternalCtx} {targets : List Lft}
    (members : targets ⊆ L.map Prod.fst) : CallBorrowLifetimes L E targets :=
  fun κ member => ⟨κ, members member, .refl κ⟩

/-- The active local name and the ordered slots of its argument contract. -/
structure LocalTarget where
  name : String
  entryL : LocalCtx
  arity : Nat
  slots : Vector Slot arity

/-- Local continuation contracts in lexical order, with the newest first. -/
abbrev LocalTargets := List LocalTarget

/-- A jump uses the named target with exactly the declared arity and slots. -/
def LocalTargets.Lookup (K : LocalTargets) (name : String) (entryL : LocalCtx)
    {n : Nat} (slots : Vector Slot n) : Prop :=
  ⟨name, entryL, n, slots⟩ ∈ K

/-- The frozen continuation-context weakening and permutation for unchanged contracts. -/
def LocalTargets.Incl (available required : LocalTargets) : Prop :=
  required ⊆ available

/-- Local lifetime context inclusion from
[appendix §1.4.3](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=9).
A permutation preserves every local entry and its ending obligation. -/
abbrev LocalLifetimeIncl (caller entry : LocalCtx) : Prop := caller.Perm entry

/-- Frozen structural product changes with a frame. Packing a leading unit
is the instance of product unit equivalence used to initialize the client. -/
inductive ProductContext : Context → Context → Prop where
  | split {p owner fields T frame}
      (layout : owner.contents = .initialized (.product fields))
      (take : T.Perm ((p, owner) :: frame)) (owning : owner.isOwner := by rfl) :
      ProductContext T (productParts p owner.allocation fields 0 ++ frame)
  | merge {p owner fields T frame}
      (layout : owner.contents = .initialized (.product fields)) (nonempty : fields ≠ [])
      (take : T.Perm (productParts p owner.allocation fields 0 ++ frame))
      (owning : owner.isOwner := by rfl) :
      ProductContext T ((p, owner) :: frame)
  | packUnit {p ty T frame} (take : T.Perm ((p, .whole (.initialized ty)) :: frame)) :
      ProductContext T ((p, .whole (.initialized (.product [.unit, ty]))) :: frame)

/-- The three linear entries of the split branch of frozen owned case. -/
def caseParts (p : Expr) (n : Nat) (types : List Layout) (payload : Layout) : Context :=
  [(.binOp .offset p (.lit (.int 0)), .slice n (.uninit 1)),
   (sumPayloadPath p, .slice n (.initialized payload)),
   (.binOp .offset p (.lit (.int (1 + (payload.width : Int)))),
      .slice n (.uninit (maxWidth types - payload.width)))]

/-- A branch selects the split or whole context of frozen owned case. -/
inductive CaseMode where
  | split
  | whole

def caseContext (p : Expr) (owner : Slot) (types : List Layout) (payload : Layout)
    (rest : Context) : CaseMode → Context
  | .split => caseParts p owner.allocation types payload ++ rest
  | .whole => (p, owner) :: rest

/-- Install the child's local return continuation. It frees the returned box
and terminates the child with poison. -/
def forkChild (ret : String) (size : Nat) (body : Expr) : Expr :=
  .letCont (.named ret) [.named "result"]
    (.letIn .anon (deleteExpr (size : Int) (.var "result")) (.lit .poison)) body

/-- A syntax-directed body derivation with a single unary return
continuation expecting a boxed layout and a lexical list of local targets.
Local targets have arbitrary arities and an explicit entry lifetime context.
Each body has its own return contract. Local continuations keep the enclosing
function's return contract and external lifetime requirements. Parameter
and let binders are fresh and named. -/
inductive Body : (ret : String) → (returnL : LocalCtx) →
    List String → Context → Expr → (localCont : LocalTargets := []) →
    (current : LocalCtx := returnL) → (returnTy : FunctionArgument := .owned .unit) →
    (external : ExternalCtx := []) → Prop where
  /-- Frozen allocation and let. The new box has uninitialized contents. -/
  | new {ret returnL returnTy external current localCont scope T x n next} (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .whole (.uninit n)) :: T) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (newExpr (n : Int)) next) localCont current returnTy external
  /-- Frozen literal introduction with no input resources. -/
  | intLiteral {ret returnL returnTy external current localCont scope T x next} (z : Int)
      (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .value .integer) :: T)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.lit (.int z)) next) localCont current returnTy external
  | boolLiteral {ret returnL returnTy external current localCont scope T x next} (b : Bool)
      (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .value .boolean) :: T)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (Typing.boolLiteral b).toExpr next) localCont current returnTy external
  /-- Extract the two integer operands in evaluation order, keeping the residual context. -/
  | intOp {ret returnL returnTy external current localCont scope T rest x p q next}
      (op : IntOp) (fresh : x ∉ scope) (left : PathBound scope p) (right : PathBound scope q)
      (take : ExtractInputs T [(p, .value .integer), (q, .value .integer)] rest)
      (tail : Body ret returnL (x :: scope) ((.var x, .value (intOpLayout op)) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.binOp op.binOp p q) next)
        localCont current returnTy external
  /-- Frozen Boolean case. Both branches keep the same full context, including the condition. -/
  | ifBool {ret returnL returnTy external current localCont scope T p yes no}
      (bound : PathBound scope p) (condition : (p, .value .boolean) ∈ T)
      (whenTrue : Body ret returnL scope T yes localCont current returnTy external)
      (whenFalse : Body ret returnL scope T no localCont current returnTy external) :
      Body ret returnL scope T (.case p [no, yes]) localCont current returnTy external
  /-- Weaken by an immediate value slot. This does not free an allocation. -/
  | releaseValue {ret returnL returnTy external current localCont scope T rest p ty e}
      (take : Extract p (.value ty) T rest)
      (tail : Body ret returnL scope rest e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- Frozen letpath, consuming exactly the extracted entry and renaming its path. -/
  | letpath {ret returnL returnTy external current localCont scope T rest x p slot next} (fresh : x ∉ scope) (bound : PathBound scope p)
      (take : Extract p slot T rest)
      (tail : Body ret returnL (x :: scope) ((.var x, slot) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) p next) localCont current returnTy external
  /-- Frozen deletion of an exactly sized whole box. -/
  | delete {ret returnL returnTy external current localCont scope T rest p ty next} (bound : p ∈ scope)
      (take : Extract (.var p) (.whole ty) T rest) (tail : Body ret returnL scope rest next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (deleteExpr (ty.width : Int) (.var p)) next) localCont current returnTy external
  /-- Frozen unit injection. Retype the destination while its unwritten tail
  becomes padding. -/
  | sumUnit {ret returnL returnTy external current localCont scope T rest p variants next} {tag : Nat} (bound : p ∈ scope)
      (lookup : variants[tag]? = some .unit)
      (take : T.Perm ((.var p, .whole (.uninit (Layout.sum variants).width)) :: rest))
      (tail : Body ret returnL scope ((.var p, .whole (.initialized (.sum variants))) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumUnitExpr (tag : Int) (.var p)) next) localCont current returnTy external
  /-- Initialize a unit variant in a slice, keeping its allocation denominator. -/
  | sumUnitSlice {ret returnL returnTy external current localCont scope T rest p n variants next} {tag : Nat}
      (bound : PathBound scope p) (lookup : variants[tag]? = some .unit)
      (take : Extract p (.slice n (.uninit (Layout.sum variants).width)) T rest)
      (tail : Body ret returnL scope ((p, .slice n (.initialized (.sum variants))) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumUnitExpr (tag : Int) p) next)
        localCont current returnTy external
  /-- Frozen sum payload memcpy with an owning move source. The source
  keeps its allocation and becomes uninitialized. -/
  | sumMove {ret returnL returnTy external current localCont scope T rest dst src payload variants next} {tag : Nat}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (lookup : variants[tag]? = some payload)
      (take : T.Perm ((.var dst, .whole (.uninit (Layout.sum variants).width)) ::
        (.var src, .whole (.initialized payload)) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole (.initialized (.sum variants))) ::
        (.var src, .whole (.uninit payload.width)) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumMemcpyExpr (tag : Int) (payload.width : Int)
        (.var dst) (.var src)) next) localCont current returnTy external
  /-- Frozen block copy with ordered destination/source extraction and
  syntactically certified Read and Write transitions. -/
  | memcpy {ret returnL returnTy external current localCont scope T rest dst src
      dstIn dstOut srcIn srcOut ty next}
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess current external dstIn ty dstOut) (read : ReadAccess current external srcIn ty srcOut)
      (take : ExtractInputs T [(dst, dstIn), (src, srcIn)] rest)
      (tail : Body ret returnL scope ((dst, dstOut) :: (src, srcOut) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (memcpyExpr dst (.lit (.int ty.width)) src) next)
        localCont current returnTy external
  /-- Frozen owned case. The same index selects the layout, expression, and
  choice of branch context. Branches may choose either context independently. -/
  | caseOwn {ret returnL returnTy external current localCont scope T rest p owner variants} (arms : List (Expr × CaseMode))
      (bound : PathBound scope p)
      (sum : owner.contents = .initialized (.sum variants))
      (take : Extract p owner T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        Body ret returnL scope (caseContext p owner variants payload rest mode) e localCont current returnTy external)
      (owning : owner.isOwner := by rfl) :
      Body ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst)) localCont current returnTy external
  /-- Frozen context borrowing for an initialized whole box at the same path. -/
  | borrowBox {ret returnL returnTy external current localCont scope T rest p ty κ e} (bound : PathBound scope p)
      (take : Extract p (.whole (.initialized ty)) T rest)
      (tail : Body ret returnL scope ((p, .unique κ ty) :: (p, .blockedBox κ ty) :: rest)
        e localCont current returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Frozen context reborrow at the extracted path. The original unique
  loan is blocked until the shorter lifetime ends. -/
  | reborrowUnique {ret returnL returnTy external current localCont scope T rest p ty short long e}
      (bound : PathBound scope p) (incl : LifetimeInclusion current external short long)
      (take : Extract p (.unique long ty) T rest)
      (tail : Body ret returnL scope ((p, .unique short ty) :: (p, .blockedUnique short long ty) :: rest)
        e localCont current returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Frozen `tctx_share` at the same path and lifetime. Consume the unique
  view while retaining the entire frame, including any blocked owner. -/
  | shareUnique {ret returnL returnTy external current localCont scope T rest p ty κ e}
      (bound : PathBound scope p) (live : CallLifetime current κ external)
      (take : Extract p (.unique κ ty) T rest)
      (tail : Body ret returnL scope ((p, .shared κ ty) :: rest) e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- Frozen letpath with Copy extraction of a shared reference. -/
  | aliasShared {ret returnL returnTy external current localCont scope T p x ty κ next}
      (fresh : x ∉ scope) (bound : PathBound scope p) (known : (p, .shared κ ty) ∈ T)
      (tail : Body ret returnL (x :: scope) ((.var x, .shared κ ty) :: T) next
        localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) p next) localCont current returnTy external
  /-- Discard a shared reference entry while retaining blocked owners. -/
  | releaseShared {ret returnL returnTy external current localCont scope T rest p κ ty e}
      (take : Extract p (.shared κ ty) T rest)
      (tail : Body ret returnL scope rest e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- Whole-borrow arm of frozen unique case, using a syntactic liveness witness. -/
  | caseUnique {ret returnL returnTy external current localCont scope T rest p κ variants} (arms : List Expr)
      (bound : PathBound scope p) (live : CallLifetime current κ external)
      (take : Extract p (.unique κ (.sum variants)) T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e, variants[i]? = some payload → arms[i]? = some e →
        Body ret returnL scope ((p, .unique κ (.sum variants)) :: rest) e localCont current returnTy external) :
      Body ret returnL scope T (.case (.read .na1 p) arms) localCont current returnTy external
  /-- Affine weakening discharges the view; the blocked owner's death wand remains. -/
  | releaseUnique {ret returnL returnTy external current localCont scope T rest p κ ty e}
      (take : Extract p (.unique κ ty) T rest)
      (tail : Body ret returnL scope rest e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- Rejoin the three slices of a whole allocation as uninitialized cells
  and delete at the original base. The tag requires no type information. -/
  | deleteParts {ret returnL returnTy external current localCont scope T rest p variants payload next} (bound : PathBound scope p)
      (variant : payload ∈ variants)
      (take : T.Perm (caseParts p (Layout.sum variants).width variants payload ++ rest))
      (tail : Body ret returnL scope rest next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (deleteExpr ((Layout.sum variants).width : Int) p) next) localCont current returnTy external
  /-- The contextual instance of F-consequence for checked product changes. -/
  | productContext {ret returnL returnTy external current localCont scope T U e} (changeCtx : ProductContext T U) (tail : Body ret returnL scope U e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- The continuation-context component of frozen F-consequence. -/
  | contContext {ret returnL returnTy external current localCont required scope T e} (incl : LocalTargets.Incl localCont required)
      (tail : Body ret returnL scope T e required current returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Reorder the complete local lifetime context before the body. -/
  | lifetimeContext {ret returnL returnTy external current required localCont scope T e} (incl : LocalLifetimeIncl current required)
      (tail : Body ret returnL scope T e localCont required returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Begin a lifetime, with the tail derivation uniform in the fresh index. -/
  | newLifetime {ret returnL returnTy external current localCont scope T next} (parents : List Lft)
      (tail : ∀ κ : Lft, Body ret returnL scope T next localCont ((κ, parents) :: current) returnTy external) :
      Body ret returnL scope T (.letIn .anon newLifetimeExpr next) localCont current returnTy external
  /-- Begin a lifetime while exposing the fresh singleton in the syntactic
  index. This is the same executable marker as `newLifetime`. -/
  | newLifetimeWithAtom {ret returnL returnTy external current localCont scope T next}
      (parents : List Lft)
      (tail : ∀ a : AtomicLft, Body ret returnL scope T next localCont
        ((lifetimeWithParents parents a, parents) :: current) returnTy external) :
      Body ret returnL scope T (.letIn .anon newLifetimeExpr next) localCont current returnTy external
  /-- End the head lifetime and restore its matching blocked owners. -/
  | endLifetime {ret returnL returnTy external current localCont scope T next κ parents}
      (tail : Body ret returnL scope (unblockContext κ T) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon endLifetimeExpr next) localCont ((κ, parents) :: current) returnTy external
  /-- Frozen unary jump consuming the singleton boxed unit input. The
  zero-width uninitialized box is admissible by the frozen unit equivalence. -/
  | jump {ret returnL external localCont scope T p ty} (retBound : ret ∈ scope) (bound : p ∈ scope)
      (unit : ty = .initialized .unit ∨ ty = .uninit 0) (take : T.Perm [(.var p, .whole ty)]) :
      Body ret returnL scope T (.app (.var ret) [.var p]) localCont returnL (.owned .unit) external

  /-- Frozen nonrecursive continuation definition. The continuation can capture
  surrounding values. Its linear context consists solely of the declared
  arguments. The body sees the earlier targets, and the new target is
  scoped to the remainder. -/
  | letCont {ret returnL returnTy external current entryL localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret returnL (params.toList ++ scope) (argumentContext params slots) cont localCont entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, slots⟩ :: localCont) current returnTy external) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont current returnTy external
  /-- Frozen recursive continuation definition. The body has the declared
  argument resources and can jump to its own contract or an earlier target. -/
  | letContRec {ret returnL returnTy external current entryL localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret returnL (label :: (params.toList ++ scope)) (argumentContext params slots)
        cont (⟨label, entryL, n, slots⟩ :: localCont) entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, slots⟩ :: localCont) current returnTy external) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont current returnTy external
  /-- Frozen jump to a lexical local target, with the full ordered input context. -/
  | jumpLocal {ret returnL returnTy external current entryL localCont n scope T label} {slots : Vector Slot n} (args : Vector String n)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (targetBound : label ∈ scope) (target : LocalTargets.Lookup localCont label entryL slots)
      (lifetimes : LocalLifetimeIncl current entryL)
      (take : ExtractInputs T (argumentContext args slots)) :
      Body ret returnL scope T (.app (.var label) (args.toList.map Expr.var)) localCont current returnTy external

  /-- Frozen single-cell assignment consumes the value and applies Write. -/
  | assign {ret returnL returnTy external current localCont scope T rest dst src dstIn dstOut slot ty next}
      (value : Boxable slot ty) (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess current external dstIn ty dstOut)
      (take : ExtractInputs T [(dst, dstIn), (src, slot)] rest)
      (tail : Body ret returnL scope ((dst, dstOut) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (.write .na1 dst src) next) localCont current returnTy external
  /-- Frozen single-cell dereference binds the extracted value and returns
  the source at the exact Read transition's output slot. -/
  | deref {ret returnL returnTy external current localCont scope T rest p x slot ty srcIn srcOut next}
      (value : Boxable slot ty) (fresh : x ∉ scope) (bound : PathBound scope p)
      (read : ReadAccess current external srcIn ty srcOut) (take : Extract p srcIn T rest)
      (tail : Body ret returnL (x :: scope) ((.var x, slot) :: (p, srcOut) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.read .na1 p) next) localCont current returnTy external
  /-- Return the exact declared box, including its borrow lifetime if present. -/
  | returnBox {ret returnL returnTy external localCont scope T p}
      (retBound : ret ∈ scope) (bound : p ∈ scope)
      (take : Extract (.var p) (.whole returnTy.contents) T []) :
      Body ret returnL scope T (.app (.var ret) [.var p]) localCont returnL returnTy external

  /-- Capture-free frozen function introduction. The anonymous self binder
  makes the body nonrecursive. Its only ownership comes from its parameters. -/
  | letFunction {ret returnL returnTy external current localCont n scope T name calleeRet fn next}
      (params : Vector String n) (scheme : FunctionScheme n)
      (fresh : name ∉ scope) (distinct : params.toList.Nodup) (returnFresh : calleeRet ∉ params.toList)
      (callee : ∀ (selected : scheme.Parameter) (call : Lft),
        let signature := scheme.instantiate selected
        Body calleeRet [(call, [])] (calleeRet :: params.toList)
          (argumentContext params signature.slots) fn [] [(call, [])] signature.result (signature.external call))
      (tail : Body ret returnL (name :: scope) ((.var name, .function scheme) :: T) next
        localCont current returnTy external) :
      Body ret returnL scope T
        (.letIn (.named name) (.recursive .anon (.named calleeRet :: (params.toList.map Binder.named)) fn) next)
        localCont current returnTy external

  /-- Capture-free frozen `type_rec`. Only the function body sees the self
  slot, and this slot carries the same scheme under every instantiation. -/
  | letRecFunction {ret returnL returnTy external current localCont n scope T name self calleeRet fn next}
      (params : Vector String n) (scheme : FunctionScheme n)
      (fresh : name ∉ scope) (distinct : params.toList.Nodup) (returnFresh : calleeRet ∉ params.toList)
      (selfFresh : self ∉ calleeRet :: params.toList)
      (callee : ∀ (selected : scheme.Parameter) (call : Lft),
        let signature := scheme.instantiate selected
        Body calleeRet [(call, [])] (self :: calleeRet :: params.toList)
          ((.var self, .function scheme) :: argumentContext params signature.slots)
          fn [] [(call, [])] signature.result (signature.external call))
      (tail : Body ret returnL (name :: scope) ((.var name, .function scheme) :: T) next
        localCont current returnTy external) :
      Body ret returnL scope T
        (.letIn (.named name) (.recursive (.named self) (.named calleeRet :: params.toList.map Binder.named) fn) next)
        localCont current returnTy external

  /-- Frozen recursive introduction with one captured function entry. The
  result retains the original caller context, which supplies a copy. -/
  | letRecFunctionCapture
      {ret returnL returnTy external current localCont n m scope T name self calleeRet capture fn next}
      (params : Vector String n) (scheme : FunctionScheme n) (capturedScheme : FunctionScheme m)
      (fresh : name ∉ scope) (distinct : params.toList.Nodup) (returnFresh : calleeRet ∉ params.toList)
      (selfFresh : self ∉ calleeRet :: params.toList)
      (visible : capture ∉ self :: calleeRet :: params.toList)
      (captured : (.var capture, .function capturedScheme) ∈ T)
      (callee : ∀ (selected : scheme.Parameter) (call : Lft),
        let signature := scheme.instantiate selected
        Body calleeRet [(call, [])]
          (self :: calleeRet :: (params.toList ++ visibleScope scope (self :: calleeRet :: params.toList)))
          ((.var self, .function scheme) ::
            (argumentContext params signature.slots ++ [(.var capture, .function capturedScheme)]))
          fn [] [(call, [])] signature.result (signature.external call))
      (tail : Body ret returnL (name :: scope) ((.var name, .function scheme) :: T) next
        localCont current returnTy external) :
      Body ret returnL scope T
        (.letIn (.named name) (.recursive (.named self) (.named calleeRet :: params.toList.map Binder.named) fn) next)
        localCont current returnTy external

  /-- Frozen letcall installs a unary result continuation and calls the known
  callee. It receives the exact boxed result and residual context after the
  fresh call lifetime ends. Each borrow is reached from a caller local. -/
  | letCallWithInclusion {ret returnL returnTy external current localCont n scope T rest fn out next}
      (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
      (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (known : (.var fn, .function scheme) ∈ T)
      (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
      (borrowsLive : CallBorrowLifetimes current external (scheme.instantiate selected).borrowLifetimes)
      (declared : CallOutlives current external (scheme.instantiate selected).declaredOutlives)
      (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
      (tail : Body ret returnL (out :: scope) ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out) next)
        localCont current returnTy external

  /-- Fork with a separate child return and exact ordered Send inputs.
  The child starts without the caller's lifetimes or continuations. -/
  | forkSend {ret returnL returnTy external current localCont n scope T rest childRet child next}
      (names : Vector String n) (slots : Vector Slot n) (result : Layout)
      (distinct : (childRet :: names.toList).Nodup)
      (bound : ∀ name ∈ names.toList, name ∈ scope)
      (send : ∀ entry ∈ argumentContext names slots, SendSlot entry.2)
      (take : ExtractInputs T (argumentContext names slots) rest)
      (worker : Body childRet [] (childRet :: names.toList) (argumentContext names slots)
        child [] [] (.owned result) external)
      (tail : Body ret returnL scope rest next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (.fork (forkChild childRet result.width child)) next)
        localCont current returnTy external

  /-- Frozen weakening for a persistent function value. -/
  | forgetFunction {ret returnL returnTy external current localCont n scope T rest p e}
      {scheme : FunctionScheme n} (take : Extract p (.function scheme) T rest)
      (tail : Body ret returnL scope rest e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external

/-- Single-function specialization of the Send fork. -/
theorem Body.forkFunction {ret returnL returnTy external current localCont n scope T rest fn childRet child next}
    (scheme : FunctionScheme n) (result : Layout)
    (bound : fn ∈ scope) (distinct : childRet ≠ fn) (take : Extract (.var fn) (.function scheme) T rest)
    (worker : Body childRet [] [childRet, fn] [(.var fn, .function scheme)] child [] [] (.owned result) external)
    (tail : Body ret returnL scope rest next localCont current returnTy external) :
    Body ret returnL scope T (.letIn .anon (.fork (forkChild childRet result.width child)) next)
      localCont current returnTy external := by
  have one : argumentContext #v[fn] #v[.function scheme] = [(.var fn, .function scheme)] := by
    simp [argumentContext]
  apply Body.forkSend #v[fn] #v[.function scheme] result (by simp [distinct]) (by simpa using bound)
  · rw [one]
    intro entry mem
    rcases List.mem_singleton.mp mem with rfl
    exact .function scheme
  · rw [one]
    exact .cons take .nil
  · rw [one]
    exact worker
  · exact tail

/-- Shortening followed by sharing at the requested lifetime. The original
unique view stays blocked until the shorter lifetime ends. -/
theorem Body.shareReborrowed {ret returnL returnTy external current localCont scope T rest p ty short long e}
    (bound : PathBound scope p) (incl : LifetimeInclusion current external short long)
    (live : CallLifetime current short external) (take : Extract p (.unique long ty) T rest)
    (tail : Body ret returnL scope ((p, .shared short ty) :: (p, .blockedUnique short long ty) :: rest)
      e localCont current returnTy external) :
    Body ret returnL scope T e localCont current returnTy external :=
  .reborrowUnique bound incl take (.shareUnique bound live (.perm (.refl _)) tail)

theorem Body.move {ret returnL returnTy external current localCont scope T rest dst src ty next}
    (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
    (take : T.Perm ((.var dst, .whole (.uninit ty.width)) :: (.var src, .whole ty) :: rest))
    (tail : Body ret returnL scope ((.var dst, .whole ty) :: (.var src, .whole (.uninit ty.width)) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn .anon (memcpyExpr (.var dst) (.lit (.int ty.width)) (.var src)) next)
      localCont current returnTy external :=
  .memcpy (.var dstBound) (.var srcBound) (.whole (.uninit ty.width) ty rfl) (.moveWhole ty)
    (.cons (.perm take) (.cons (.perm (.refl _)) .nil)) tail

theorem Body.copyShared {ret returnL returnTy external current localCont scope T rest dst src κ ty next}
    (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
    (live : CallLifetime current κ external)
    (take : ExtractInputs T [(dst, .whole (.uninit ty.width)), (src, .shared κ ty)] rest)
    (tail : Body ret returnL scope ((dst, .whole (.initialized ty)) :: (src, .shared κ ty) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn .anon (memcpyExpr dst (.lit (.int ty.width)) src) next)
      localCont current returnTy external :=
  .memcpy dstBound srcBound (.whole (.uninit ty.width) (.initialized ty) rfl) (.copyShared κ ty live) take tail

theorem Boxable.width_eq {slot : Slot} {ty : Contents} (value : Boxable slot ty) : ty.width = 1 := by
  cases value with
  | layout _ width => exact width
  | unique | callback => rfl

theorem Boxable.hasty {slot : Slot} {ty : Contents} (value : Boxable slot ty) : slot.isHasty := by
  cases value <;> rfl

theorem Body.packValue {ret returnL returnTy external current localCont scope T rest dst src slot contents next}
    (value : Boxable slot contents) (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
    (take : T.Perm ((.var dst, .whole (.uninit 1)) :: (.var src, slot) :: rest))
    (tail : Body ret returnL scope ((.var dst, .whole contents) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn .anon (.write .na1 (.var dst) (.var src)) next)
      localCont current returnTy external :=
  .assign value (.var dstBound) (.var srcBound) (.whole (.uninit 1) contents value.width_eq.symm)
    (.cons (.perm take) (.cons (.perm (.refl _) value.hasty) .nil)) tail

theorem Body.unpackValue {ret returnL returnTy external current localCont scope T rest p x slot contents next}
    (value : Boxable slot contents) (fresh : x ∉ scope) (bound : p ∈ scope)
    (take : Extract (.var p) (.whole contents) T rest)
    (tail : Body ret returnL (x :: scope) ((.var x, slot) :: (.var p, .whole (.uninit 1)) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn (.named x) (.read .na1 (.var p)) next) localCont current returnTy external := by
  apply Body.deref value fresh (.var bound) (.moveWhole contents) take
  simpa only [value.width_eq] using tail

theorem Body.packUnique {ret returnL returnTy external current localCont scope T rest dst src κ ty next}
    (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
    (take : T.Perm ((.var dst, .whole (.uninit 1)) :: (.var src, .unique κ ty) :: rest))
    (tail : Body ret returnL scope ((.var dst, .whole (.unique κ ty)) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn .anon (.write .na1 (.var dst) (.var src)) next)
      localCont current returnTy external :=
  .packValue (.unique κ ty) dstBound srcBound take tail

theorem Body.unpackUnique {ret returnL returnTy external current localCont scope T rest p x κ ty next}
    (fresh : x ∉ scope) (bound : p ∈ scope)
    (take : Extract (.var p) (.whole (.unique κ ty)) T rest)
    (tail : Body ret returnL (x :: scope)
      ((.var x, .unique κ ty) :: (.var p, .whole (.uninit 1)) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (.letIn (.named x) (.read .na1 (.var p)) next)
      localCont current returnTy external :=
  .unpackValue (.unique κ ty) fresh bound take tail

/-- Ordinary calls with borrowed lifetime slots supplied directly by the caller's locals. -/
theorem Body.letCall {ret returnL returnTy external current localCont n scope T rest fn out next}
    (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
    (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
    (bound : ∀ p ∈ args.toList, p ∈ scope)
    (known : (.var fn, .function scheme) ∈ T)
    (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
    (borrowsLive : (scheme.instantiate selected).borrowLifetimes ⊆ current.map Prod.fst)
    (declared : CallOutlives current external (scheme.instantiate selected).declaredOutlives)
    (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
    (tail : Body ret returnL (out :: scope) ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out) next)
      localCont current returnTy external :=
  .letCallWithInclusion scheme selected args fresh labelFresh distinct fnBound bound known live
    (call_borrows_from_membership borrowsLive) declared take tail

/-- A closed main is derivable at each call lifetime supplied by the frozen function type. -/
abbrev MainDerivation (ret : String) (e : Expr) : Prop :=
  ∀ κ : Lft, Body ret [(κ, [])] [ret] [] e

abbrev Environment := List (String × Value)

def Environment.names (env : Environment) : List String := env.map Prod.fst

/-- Close variables using the existing CPS substitution. The newest
binding is installed last, after closing the surrounding scope. -/
def Environment.close (env : Environment) (e : Expr) : Expr :=
  env.foldl (fun body (x, v) => body.subst x v.toExpr) e

section Interpretation

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def Layout.interp : Layout → PackedType GF
    | .unit => packedUnit
    | .integer => intPacked
    | .boolean => boolPacked
    | .sum variants => packedSum (interpVariants variants)
    | .product fields => packedProduct (interpVariants fields)

  noncomputable def interpVariants : List Layout → List (PackedType GF)
    | [] => []
    | ty :: rest => ty.interp :: interpVariants rest
end

noncomputable def SignatureArgument.interpWith {C : Type} (callback : C → PackedType GF) :
    SignatureArgument Lft C → PackedType GF
  | .owned ty => ty.interp
  | .unique κ ty => Shared.UniqueRef.packedUniqueRef κ ty.interp
  | .callback scheme => callback scheme

noncomputable def Signature.interpWith {n : Nat} {C : Type} (callback : C → PackedType GF)
    (signature : Signature n Lft C) : FunctionParams GF n :=
  ⟨Signature.external signature, signature.args.map (SignatureArgument.interpWith callback),
    signature.result.interpWith callback⟩

noncomputable def CallbackScheme.interp (scheme : CallbackScheme) : PackedType GF :=
  packedFunction (fun x : SignatureScheme.Parameter scheme.2 =>
    Signature.interpWith Empty.elim (SignatureScheme.instantiate scheme.2 x))

noncomputable def SignatureArgument.interp : FunctionArgument → PackedType GF :=
  SignatureArgument.interpWith CallbackScheme.interp

noncomputable def Signature.interp {n : Nat} (signature : FunctionSignature n) : FunctionParams GF n :=
  Signature.interpWith CallbackScheme.interp signature

noncomputable def SignatureScheme.interp {n : Nat} (scheme : FunctionScheme n)
    (x : SignatureScheme.Parameter scheme) : FunctionParams GF n :=
  Signature.interp (SignatureScheme.instantiate scheme x)

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own
  | .unique κ ty => uniqOwnership κ ty.interp.own
  | .callback scheme => (CallbackScheme.interp (GF := GF) scheme).own

noncomputable def Slot.own : Slot → Ownership GF
  | .whole ty => boxOwnership ty.width ty.own
  | .slice n ty => Borrow.ownPtrOwnership n ty.width ty.own
  | .value ty => ty.interp.own
  | .unique κ ty | .blockedUnique _ κ ty => uniqOwnership κ ty.interp.own
  | .shared κ ty => (sharedRef κ ty.interp).own
  | .blockedBox _ ty => boxOwnership ty.width ty.interp.own
  | .function scheme => functionOwnership scheme.interp

noncomputable def Slot.entry (slot : Slot) (p : Expr) : TypeCtxEntry GF :=
  match slot with
  | .blockedBox κ _ | .blockedUnique κ _ _ => .blocked p κ slot.own
  | _ => .hasty p slot.own

noncomputable def Context.interp (env : Environment) (T : Context) : TypeCtx GF :=
  T.map fun (p, slot) => slot.entry (env.close p)

/-- The interpreted linear input, in the frozen order of the argument vector. -/
noncomputable def ownedInputs {n : Nat} (slots : Vector Slot n) (args : Vector Value n) : TypeCtx GF :=
  (args.zipWith (fun v slot => slot.entry v.toExpr) slots).toList

/-- The semantic contract of a named local continuation. -/
noncomputable def ownedEntry {n : Nat} (L : LocalCtx) (slots : Vector Slot n) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, n, ownedInputs slots⟩

/-- The semantic contract of the outer return continuation. -/
noncomputable def returnEntry (L : LocalCtx) (k : Value) (ty : FunctionArgument := .owned .unit) : ContCtxEntry GF :=
  ⟨k, L, 1, fun args => [.hasty (args[0]).toExpr (packedBox ty.interp)]⟩

/-- Interpret each lexical local in order with its resolved value, followed by
the outer return at its fixed lifetime context. -/
inductive ContinuationsInterp (returnL : LocalCtx) (ret : String) (env : Environment) :
    LocalTargets → ContCtx GF → (returnTy : FunctionArgument := .owned .unit) → Prop where
  | nil {k : Value} {returnTy : FunctionArgument} (resolved : env.close (.var ret) = k.toExpr) :
      ContinuationsInterp returnL ret env [] [returnEntry returnL k returnTy] returnTy
  | cons {target : LocalTarget} {K : LocalTargets} {k : Value} {C : ContCtx GF} {returnTy : FunctionArgument}
      (resolved : env.close (.var target.name) = k.toExpr) (tail : ContinuationsInterp returnL ret env K C returnTy) :
      ContinuationsInterp returnL ret env (target :: K) (ownedEntry target.entryL target.slots k :: C) returnTy

end Interpretation

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
