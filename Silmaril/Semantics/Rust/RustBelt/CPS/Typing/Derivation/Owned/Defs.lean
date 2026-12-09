module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Batteries.Data.List.Basic
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeRef.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Substitution.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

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

/-- The finite source type fragment. A layout embeds the existing scalar
and aggregate grammar. The other constructors allow pointers inside their
pointees, fields and variants at any finite depth. -/
inductive CoreType where
  | layout (ty : Layout)
  | owned (allocation : Nat) (pointee : CoreType)
  | unique (lifetime : Lft) (pointee : CoreType)
  | shared (lifetime : Lft) (pointee : CoreType)
  | product (fields : List CoreType)
  | sum (variants : List CoreType)
  | recursive (body : RecursiveBody) (guarded : body.Guarded)

mutual
  def CoreType.width : CoreType → Nat
    | .layout ty => ty.width
    | .owned .. | .unique .. | .shared .. => 1
    | .product fields => CoreType.totalWidth fields
    | .sum variants => 1 + CoreType.maxWidth variants
    | .recursive body _ => body.width 1

  def CoreType.totalWidth : List CoreType → Nat
    | [] => 0
    | ty :: rest => ty.width + CoreType.totalWidth rest

  def CoreType.maxWidth : List CoreType → Nat
    | [] => 0
    | ty :: rest => max ty.width (CoreType.maxWidth rest)
end

mutual
  /-- Replace the single bound occurrence with its folded type. -/
  def unfoldBody (self : CoreType) : RecursiveBody → CoreType
    | .self => self
    | .unit => .layout .unit
    | .integer => .layout .integer
    | .boolean => .layout .boolean
    | .owned n body => .owned n (unfoldBody self body)
    | .unique κ body => .unique κ (unfoldBody self body)
    | .shared κ body => .shared κ (unfoldBody self body)
    | .product fields => .product (unfoldBodies self fields)
    | .sum variants => .sum (unfoldBodies self variants)

  def unfoldBodies (self : CoreType) : List RecursiveBody → List CoreType
    | [] => []
    | head :: tail => unfoldBody self head :: unfoldBodies self tail
end

/-- Arithmetic returns an integer, and signed comparison returns a Boolean. -/
def intOpLayout : IntOp → Layout
  | .plus | .minus => .integer
  | .le => .boolean

/-- A data type in a function contract. References can use bound or
fixed lifetimes at any depth. Closed layouts embed the scalar types. -/
inductive SignatureType (α : Type) where
  | layout (ty : Layout)
  | owned (allocation : Nat) (ty : SignatureType α)
  | unique (lifetime : α) (ty : SignatureType α)
  | shared (lifetime : α) (ty : SignatureType α)
  | product (fields : List (SignatureType α))
  | sum (variants : List (SignatureType α))

mutual
  def SignatureType.mapLifetime {α β : Type} (f : α → β) : SignatureType α → SignatureType β
    | .layout ty => .layout ty
    | .owned n ty => .owned n (ty.mapLifetime f)
    | .unique κ ty => .unique (f κ) (ty.mapLifetime f)
    | .shared κ ty => .shared (f κ) (ty.mapLifetime f)
    | .product fields => .product (SignatureType.mapFields f fields)
    | .sum variants => .sum (SignatureType.mapFields f variants)

  def SignatureType.mapFields {α β : Type} (f : α → β) :
      List (SignatureType α) → List (SignatureType β)
    | [] => []
    | ty :: rest => ty.mapLifetime f :: SignatureType.mapFields f rest
end

mutual
  def SignatureType.toCore : SignatureType Lft → CoreType
    | .layout ty => .layout ty
    | .owned n ty => .owned n ty.toCore
    | .unique κ ty => .unique κ ty.toCore
    | .shared κ ty => .shared κ ty.toCore
    | .product fields => .product (SignatureType.fieldsToCore fields)
    | .sum variants => .sum (SignatureType.fieldsToCore variants)

  def SignatureType.fieldsToCore : List (SignatureType Lft) → List CoreType
    | [] => []
    | ty :: rest => ty.toCore :: SignatureType.fieldsToCore rest
end

mutual
  /-- The ordered `ty_lfts` and `ty_wf_E` of the frozen type constructors. -/
  def SignatureType.requirements {α : Type} : SignatureType α → List α × List (α × α)
    | .layout _ => ([], [])
    | .owned _ ty => ty.requirements
    | .unique κ ty | .shared κ ty =>
      let inside := ty.requirements
      ([κ], inside.2 ++ inside.1.map (fun α => (κ, α)))
    | .product fields | .sum fields => SignatureType.fieldRequirements fields

  def SignatureType.fieldRequirements {α : Type} :
      List (SignatureType α) → List α × List (α × α)
    | [] => ([], [])
    | ty :: rest =>
      let first := ty.requirements
      let more := SignatureType.fieldRequirements rest
      (first.1 ++ more.1, first.2 ++ more.2)
end

/-- The lifetime vocabulary of one signature. -/
inductive SignatureBinder where
  | concrete
  | indexed (count : Nat)

abbrev SignatureBinder.Ref : SignatureBinder → Type
  | .concrete => Lft
  | .indexed count => LifetimeRef count

def SignatureBinder.fixedRef : (binder : SignatureBinder) → Lft → binder.Ref
  | .concrete => id
  | .indexed _ => LifetimeRef.fixed

mutual
  /-- A boxed callable signature can itself accept and return callables.
  Each signature binds its own lifetime parameters. -/
  inductive CallbackScheme where
    | fixed {n : Nat} (args : SignatureArguments .concrete n) (result : SignatureArgument .concrete)
        (declaredOutlives : ExternalCtx := [])
    | forLifetimes {n m : Nat} (args : SignatureArguments (.indexed m) n)
        (result : SignatureArgument (.indexed m))
        (declaredOutlives : List (LifetimeRef m × LifetimeRef m) := [])

  /-- A single boxed argument or result type. -/
  inductive SignatureArgument : SignatureBinder → Type where
    | owned {binder : SignatureBinder} (layout : Layout) : SignatureArgument binder
    | unique {binder : SignatureBinder} (lifetime : binder.Ref) (pointee : Layout) : SignatureArgument binder
    | callback {binder : SignatureBinder} (signature : CallbackScheme) : SignatureArgument binder
    | core {binder : SignatureBinder} (ty : SignatureType binder.Ref) : SignatureArgument binder
    /-- A scopedPayload payload whose enclosing lifetime positions are already selected. -/
    | scopedPayload {binder : SignatureBinder} (payload : ScopedPayload) : SignatureArgument binder

  /-- The recursive argument sequence carries its arity. Conversion to
  the existing CPS vector preserves the order of appended arguments. -/
  inductive SignatureArguments : SignatureBinder → Nat → Type where
    | nil {binder : SignatureBinder} : SignatureArguments binder 0
    | push {binder : SignatureBinder} {n : Nat} : SignatureArguments binder n → SignatureArgument binder → SignatureArguments binder (n + 1)
end

def SignatureArguments.toVector {binder : SignatureBinder} {n : Nat} : SignatureArguments binder n → Vector (SignatureArgument binder) n
  | .nil => #v[]
  | .push args arg => args.toVector.push arg

structure Signature (n : Nat) (binder : SignatureBinder) where
  args : Vector (SignatureArgument binder) n
  result : SignatureArgument binder
  /-- In each pair, the second lifetime outlives the first. -/
  declaredOutlives : List (binder.Ref × binder.Ref) := []

/-- An ordered signature with fixed lifetimes or an indexed lifetime binder. -/
inductive SignatureScheme (n : Nat) where
  | fixed (signature : Signature n .concrete)
  | forLifetimes {m : Nat} (signature : Signature n (.indexed m))
  | recursiveCallable (signature : RecursiveCallable n)

/-- Outer variables visible in a function body after installing its own binders. -/
def visibleScope (outer binders : List String) : List String :=
  outer.filter (fun name => !binders.contains name)

abbrev FunctionArgument (binder : SignatureBinder := .concrete) := SignatureArgument binder
abbrev FunctionSignature (n : Nat) (binder : SignatureBinder := .concrete) := Signature n binder
abbrev FunctionScheme (n : Nat) := SignatureScheme n

abbrev FunctionScheme.fixed {n : Nat} := @SignatureScheme.fixed n
abbrev FunctionScheme.forLifetimes {n : Nat} := @SignatureScheme.forLifetimes n

def CallbackScheme.arity : CallbackScheme → Nat
  | .fixed (n := n) .. | .forLifetimes (n := n) .. => n

def CallbackScheme.toScheme (callback : CallbackScheme) : FunctionScheme callback.arity :=
  match callback with
  | .fixed args result edges => .fixed ⟨args.toVector, result, edges⟩
  | .forLifetimes args result edges => .forLifetimes ⟨args.toVector, result, edges⟩

/-- The pointee of an owning entry. Boxed unique views and callback values each occupy one cell. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)
  | typed (ty : CoreType)
  | ownedPointer (allocation : Nat) (pointee : Layout)
  | unique (lifetime : Lft) (pointee : Layout)
  | callback (signature : CallbackScheme)
  | scopedPayload (payload : ScopedPayload)

abbrev Contents.recursiveCallable {n : Nat} (signature : RecursiveCallable n) : Contents :=
  .scopedPayload ⟨signature, .data .self⟩

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width
  | .typed ty => ty.width
  | .ownedPointer .. | .unique .. | .callback .. => 1
  | .scopedPayload payload => payload.width

/-- The two possible inner pointer heads of a frozen nested load. -/
inductive NestedPointer where
  | ownedType (allocation : Nat) (pointee : CoreType)
  | uniqueType (lifetime : Lft) (pointee : CoreType)

/-- The original layout-only spelling of an owning pointer head. -/
abbrev NestedPointer.owned (n : Nat) (ty : Layout) : NestedPointer := .ownedType n (.layout ty)

/-- The original layout-only spelling of a unique pointer head. -/
abbrev NestedPointer.unique (κ : Lft) (ty : Layout) : NestedPointer := .uniqueType κ (.layout ty)

def NestedPointer.type : NestedPointer → CoreType
  | .ownedType n ty => .owned n ty
  | .uniqueType κ ty => .unique κ ty

/-- Represent a core type in a box, retaining the existing slot spellings. -/
def Contents.ofCore : CoreType → Contents
  | .layout ty => .initialized ty
  | .owned n (.layout ty) => .ownedPointer n ty
  | .unique κ (.layout ty) => .unique κ ty
  | ty => .typed ty

theorem core_contents_width (ty : CoreType) : (Contents.ofCore ty).width = ty.width := by
  cases ty with
  | owned _ ty | unique _ ty => cases ty <;> rfl
  | layout | shared | product | sum | recursive => rfl

def NestedPointer.contents (pointer : NestedPointer) : Contents :=
  Contents.ofCore pointer.type

mutual
  /-- Closed data already expressible by the ordinary resource slots uses their
  existing spelling. Types which mention self use scoped ownership directly. -/
  def dataToCore : RecursiveBody → Option CoreType
    | .self => none
    | .unit => some (.layout .unit)
    | .integer => some (.layout .integer)
    | .boolean => some (.layout .boolean)
    | .owned n body => (dataToCore body).map (.owned n)
    | .unique κ body => (dataToCore body).map (.unique κ)
    | .shared κ body => (dataToCore body).map (.shared κ)
    | .product fields => (dataListToCore fields).map .product
    | .sum variants => (dataListToCore variants).map .sum

  def dataListToCore : List RecursiveBody → Option (List CoreType)
    | [] => some []
    | body :: rest => do
      let head ← dataToCore body
      let tail ← dataListToCore rest
      return head :: tail
end

def scopedDataCore (payload : ScopedPayload) : Option CoreType :=
  match payload.type with
  | .data body => dataToCore (body.mapLifetime (LifetimeRef.resolve #v[]))
  | .function .. => none

def scopedContents (payload : ScopedPayload) : Contents :=
  match scopedDataCore payload with
  | some ty => Contents.ofCore ty
  | none => .scopedPayload payload

def SignatureArgument.contents : FunctionArgument → Contents
  | .owned ty => .initialized ty
  | .unique κ ty => .unique κ ty
  | .callback scheme => .callback scheme
  | .core ty => Contents.ofCore ty.toCore
  | .scopedPayload payload => scopedContents payload

def SignatureArgument.mapLifetime {source target : SignatureBinder} (f : source.Ref → target.Ref) :
    SignatureArgument source → SignatureArgument target
  | .owned ty => .owned ty
  | .unique κ ty => .unique (f κ) ty
  | .callback scheme => .callback scheme
  | .core ty => .core (ty.mapLifetime f)
  | .scopedPayload payload => .scopedPayload payload

def SignatureArgument.lifetime {binder : SignatureBinder} : SignatureArgument binder → Option binder.Ref
  | .owned _ | .callback _ | .core _ | .scopedPayload _ => none
  | .unique κ _ => some κ

@[simp] def SignatureArgument.lifetimes {binder : SignatureBinder} : SignatureArgument binder → List binder.Ref
  | .core ty => ty.requirements.1
  | .scopedPayload payload => payload.requirements.lifetimes.map binder.fixedRef
  | .owned ty => (SignatureArgument.owned ty : SignatureArgument binder).lifetime.toList
  | .unique κ ty => (SignatureArgument.unique κ ty : SignatureArgument binder).lifetime.toList
  | .callback scheme => (SignatureArgument.callback scheme : SignatureArgument binder).lifetime.toList

@[simp] def SignatureArgument.wfEdges {binder : SignatureBinder} : SignatureArgument binder → List (binder.Ref × binder.Ref)
  | .core ty => ty.requirements.2
  | .scopedPayload payload => payload.requirements.external.map (Prod.map binder.fixedRef binder.fixedRef)
  | .owned _ | .unique .. | .callback _ => []

@[simp] def Signature.argLifetimes {n : Nat} {binder : SignatureBinder} (signature : Signature n binder) :=
  signature.args.toList.flatMap SignatureArgument.lifetimes

def Signature.borrowLifetimes {n : Nat} {binder : SignatureBinder} (signature : Signature n binder) : List binder.Ref :=
  signature.argLifetimes ++ signature.result.lifetimes

@[simp] def Signature.argWf {n : Nat} {binder : SignatureBinder} (signature : Signature n binder) :=
  signature.args.toList.flatMap SignatureArgument.wfEdges

/-- Requirements independent of the freshly generated call lifetime. -/
@[simp] def Signature.requiredOutlives {n : Nat} {binder : SignatureBinder} (signature : Signature n binder) :=
  signature.declaredOutlives ++ signature.argWf ++ signature.result.wfEdges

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

/-- Frozen [`FP_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L13-16).
Concatenate the declared context, argument well-formedness and outlives,
then result well-formedness and outlives. Callback types contribute empty
lists, as in the frozen `fn_wf` instance. -/
def Signature.external {n : Nat} (signature : Signature n .concrete)
    (call : Lft) : ExternalCtx :=
  signature.declaredOutlives ++ signature.argWf ++
    signature.argLifetimes.map (fun κ => (call, κ)) ++ signature.result.wfEdges ++
    signature.result.lifetimes.map (fun κ => (call, κ))

def SignatureScheme.Parameter {n : Nat} : SignatureScheme n → Type
  | .fixed _ => Unit
  | .forLifetimes (m := m) _ => Vector Lft m
  | .recursiveCallable signature => Vector Lft signature.binders

/-- Instantiate from the explicitly selected vector before introducing the
fresh call lifetime. A recursive callable closes its enclosing indices
under its own binder before resolving its declared edges. -/
def SignatureScheme.instantiate {n : Nat} (scheme : SignatureScheme n) :
    SignatureScheme.Parameter scheme → Signature n .concrete :=
  match scheme with
  | .fixed signature => fun _ => signature
  | .forLifetimes signature => fun selected =>
    let resolve := LifetimeRef.resolve selected
    ⟨signature.args.map (SignatureArgument.mapLifetime resolve),
      signature.result.mapLifetime resolve,
      signature.declaredOutlives.map (fun (short, long) => (resolve short, resolve long))⟩
  | .recursiveCallable signature => fun selected =>
    let close := signature.close selected
    ⟨(signature.inputs.subst close).toVector.map (fun ty => .scopedPayload ⟨signature, ty⟩),
      .scopedPayload ⟨signature, signature.result.subst close⟩, signature.declaredAt selected⟩

/-- Owning paths, borrowing views, blocked owners, and known functions. -/
inductive Slot where
  | whole (contents : Contents)
  | slice (allocation : Nat) (contents : Contents)
  | value (layout : Layout)
  | typed (ty : CoreType)
  | unique (lifetime : Lft) (layout : Layout)
  | shared (lifetime : Lft) (layout : Layout)
  | blockedBox (lifetime : Lft) (layout : Layout)
  | blockedUnique (blocker parent : Lft) (layout : Layout)
  | blockedShared (lifetime : Lft) (layout : Layout)
  | uniqueNested (lifetime : Lft) (pointer : NestedPointer)
  | sharedNested (lifetime : Lft) (pointer : NestedPointer)
  | blockedNestedBox (lifetime : Lft) (pointer : NestedPointer)
  | function {n : Nat} (scheme : FunctionScheme n)

/-- The layout of a slot. Only owning slots supply pointer freeability. -/
def Slot.contents : Slot → Contents
  | .whole ty | .slice _ ty => ty
  | .typed ty => .typed ty
  | .value ty | .unique _ ty | .shared _ ty | .blockedBox _ ty | .blockedUnique _ _ ty | .blockedShared _ ty => .initialized ty
  | .uniqueNested _ pointer | .sharedNested _ pointer | .blockedNestedBox _ pointer => pointer.contents
  | .function _ => .uninit 1

def Slot.allocation : Slot → Nat
  | .whole ty => ty.width
  | .slice n _ => n
  | .typed ty => ty.width
  | .value ty | .unique _ ty | .shared _ ty | .blockedBox _ ty | .blockedUnique _ _ ty | .blockedShared _ ty => ty.width
  | .uniqueNested .. | .sharedNested .. | .blockedNestedBox .. | .function _ => 1

/-- Connect a one-cell value slot to the corresponding boxed contents. -/
inductive Boxable : Slot → Contents → Prop where
  | typed (ty : CoreType) (width : ty.width = 1) : Boxable (.typed ty) (.typed ty)
  | typedWhole (ty : CoreType) : Boxable (.whole (Contents.ofCore ty)) (Contents.ofCore (.owned ty.width ty))
  | layout (ty : Layout) (width : ty.width = 1) : Boxable (.value ty) (.initialized ty)
  | unique (κ : Lft) (ty : Layout) : Boxable (.unique κ ty) (.unique κ ty)
  | ownedWhole (ty : Layout) : Boxable (.whole (.initialized ty)) (.ownedPointer ty.width ty)
  | ownedSlice (allocation : Nat) (ty : Layout) :
      Boxable (.slice allocation (.initialized ty)) (.ownedPointer allocation ty)
  | callback (scheme : CallbackScheme) :
      Boxable (.function scheme.toScheme) (.callback scheme)
  /-- Move between a folded payload and its unfolded callable slot. -/
  | recursiveCallable {n : Nat} (signature : RecursiveCallable n) :
      Boxable (.function (.recursiveCallable signature)) (.recursiveCallable signature)

/-- Blocked entries cannot be selected by hasty extraction. -/
def Slot.isHasty : Slot → Bool
  | .blockedBox .. | .blockedUnique .. | .blockedShared .. | .blockedNestedBox .. => false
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
  | .blockedShared κ' ty =>
    if intersectionKey κ' = intersectionKey κ then .shared κ' ty else .blockedShared κ' ty
  | .blockedNestedBox κ' pointer =>
    if intersectionKey κ' = intersectionKey κ then .whole pointer.contents else .blockedNestedBox κ' pointer
  | slot => slot

/-- Structural Send witnesses for capture and fork. The layout grammar
contains only scalars, products and sums, so an initialized layout carries no local loan. -/
inductive SendSlot : Slot → Prop where
  | function {n : Nat} (scheme : FunctionScheme n) : SendSlot (.function scheme)
  | box (layout : Layout) : SendSlot (.whole (.initialized layout))
  | value (layout : Layout) : SendSlot (.value layout)

/-- Recover matching blocked entries in place. All other entries keep their paths and slots. -/
def unblockContext (κ : Lft) (T : Context) : Context :=
  T.map fun (p, slot) => (p, slot.unblock κ)

/-- A variable or a frozen constant offset of a scoped path. -/
inductive PathBound (scope : List String) : Expr → Prop where
  | var {x : String} : x ∈ scope → PathBound scope (.var x)
  | offset {p : Expr} {n : Int} :
      PathBound scope p → PathBound scope (.binOp .offset p (.lit (.int n)))

/-- Actual jump arguments already denote values or are constant-offset
paths certified by an existing hasty entry. The entry stays in the context. -/
inductive JumpArgument (scope : List String) (T : Context) : Expr → Prop where
  | var {name : String} : name ∈ scope → JumpArgument scope T (.var name)
  | value (value : Value) : JumpArgument scope T value.toExpr
  | offset {base : Expr} {delta : Int} {slot : Slot} :
      PathBound scope base → (.binOp .offset base (.lit (.int delta)), slot) ∈ T →
      slot.isHasty → JumpArgument scope T (.binOp .offset base (.lit (.int delta)))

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

/-- Shared fields at the frozen prefix-sum offsets. Zero-width fields
keep their place in the list and contribute zero to the next offset. -/
def productSharedParts (p : Expr) (κ : Lft) : List Layout → Nat → Context
  | [], _ => []
  | ty :: rest, off => (productOffsetPath p off, .shared κ ty) ::
      productSharedParts p κ rest (off + ty.width)

/-- Select a hasty entry. Owned and unique projections keep linear fields
separate. Shared extraction can keep the original context in order. -/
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
  /-- Shared hasty extraction may keep the original context in order. -/
  | copyShared {p κ ty T} (member : (p, .shared κ ty) ∈ T) :
      Extract p (.shared κ ty) T T
  /-- Frozen persistent projection. The entire input context survives
  in order, including the original shared product. -/
  | projectSharedProduct {p q κ ty fields T frame rest}
      (take : T.Perm ((p, .shared κ (.product fields)) :: frame))
      (field : (productSharedParts p κ fields 0).Perm ((q, .shared κ ty) :: rest)) :
      Extract q (.shared κ ty) T T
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

/-- Exact argument slots for a vector of frozen call paths. -/
def pathArgumentContext {n : Nat} (paths : Vector Expr n) (slots : Vector Slot n) : Context :=
  (paths.zipWith Prod.mk slots).toList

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

/-- Each requested borrow follows from a lifetime loaned by the caller.
Its lender is a local, and the target can be an external lifetime. -/
def CallBorrowLifetimes (L : LocalCtx) (E : ExternalCtx) (targets : List Lft) : Prop :=
  ∀ κ ∈ targets, ∃ lender ∈ L.map Prod.fst, LifetimeInclusion L E lender κ

theorem call_borrows_from_membership {L : LocalCtx} {E : ExternalCtx} {targets : List Lft}
    (members : targets ⊆ L.map Prod.fst) : CallBorrowLifetimes L E targets :=
  fun κ member => ⟨κ, members member, .refl κ⟩

/-- A template path separates lexical paths from argument positions.
Offset operands are constant, as in `PathBound`. -/
inductive TemplatePath (arity : Nat) where
  | capture (path : Expr)
  | argument (position : Fin arity)
  | offset (path : TemplatePath arity) (delta : Int)

def TemplatePath.instantiate {n : Nat} (capture : Expr → Expr) (args : Vector Expr n) :
    TemplatePath n → Expr
  | .capture path => capture path
  | .argument i => args[i.val]
  | .offset path delta => .binOp .offset (path.instantiate capture args) (.lit (.int delta))

def TemplatePath.captured {n : Nat} : TemplatePath n → Option Expr
  | .capture path => some path
  | .argument _ => none
  | .offset path _ => path.captured

/-- An ordered context with any number of entries at argument-relative
or lexical paths. Its arity counts passed values. -/
abbrev ContextTemplate (arity : Nat) := List (TemplatePath arity × Slot)

def ContextTemplate.plug {n : Nat} (template : ContextTemplate n) (args : Vector Expr n) : Context :=
  template.map fun (path, slot) => (path.instantiate id args, slot)

def ContextTemplate.captures {n : Nat} (template : ContextTemplate n) : List Expr :=
  template.filterMap fun entry => entry.1.captured

def ContextTemplate.single (slot : Slot) (frame : Context := []) : ContextTemplate 1 :=
  (frame.map fun (path, slot) => (TemplatePath.capture path, slot)) ++ [(.argument 0, slot)]

theorem ContextTemplate.plug_single (slot : Slot) (frame : Context) (p : Expr) :
    (ContextTemplate.single slot frame).plug #v[p] = frame ++ [(p, slot)] := by
  simp [ContextTemplate.single, ContextTemplate.plug, TemplatePath.instantiate, List.map_map, Function.comp_def]

/-- Existing framed vector contracts and argument-relative templates use
the same lexical continuation context. -/
inductive LocalContract (arity : Nat) where
  | framed (slots : Vector Slot arity) (frame : Context)
  | template (input : ContextTemplate arity)

def LocalContract.captures {n : Nat} : LocalContract n → List Expr
  | .framed _ frame => frame.map Prod.fst
  | .template input => input.captures

def LocalContract.bind {n : Nat} (params : Vector String n) : LocalContract n → Context
  | .framed slots frame => frame ++ argumentContext params slots
  | .template input => input.plug (params.map Expr.var)

/-- Decode the two literal values of the frozen Boolean type. -/
def decodeBool : Value → Option Bool
  | .lit (.int 0) => some false
  | .lit (.int 1) => some true
  | _ => none

/-- A lexical target has fixed inputs or two templates selected by a
Boolean argument. The `Fin` position is in scope at the target's arity. -/
inductive TargetContract (arity : Nat) where
  | fixed (contract : LocalContract arity)
  | selectBool (position : Fin arity) (branches : Bool → ContextTemplate arity)

instance {n : Nat} : Coe (LocalContract n) (TargetContract n) where
  coe := .fixed

def TargetContract.captures {n : Nat} : TargetContract n → List Expr
  | .fixed contract => contract.captures
  | .selectBool _ branches => (branches false).captures ++ (branches true).captures

/-- The active local name, its entry lifetimes, and its exact input contract. -/
structure LocalTarget where
  name : String
  entryL : LocalCtx
  arity : Nat
  contract : TargetContract arity

def LocalTarget.framed (name : String) (entryL : LocalCtx) {n : Nat}
    (slots : Vector Slot n) (frame : Context := []) : LocalTarget :=
  ⟨name, entryL, n, .fixed (.framed slots frame)⟩

def LocalTarget.withTemplate (name : String) (entryL : LocalCtx) {n : Nat}
    (input : ContextTemplate n) : LocalTarget :=
  ⟨name, entryL, n, .fixed (.template input)⟩

def LocalTarget.selectBool (name : String) (entryL : LocalCtx) {n : Nat}
    (position : Fin n) (branches : Bool → ContextTemplate n) : LocalTarget :=
  ⟨name, entryL, n, .selectBool position branches⟩

/-- Local continuation contracts in lexical order, with the newest first. -/
abbrev LocalTargets := List LocalTarget

def LocalTargets.Lookup (K : LocalTargets) (name : String) (entryL : LocalCtx)
    {n : Nat} (slots : Vector Slot n) (frame : Context := []) : Prop :=
  LocalTarget.framed name entryL slots frame ∈ K

def LocalTargets.LookupTemplate (K : LocalTargets) (name : String) (entryL : LocalCtx)
    {n : Nat} (input : ContextTemplate n) : Prop :=
  LocalTarget.withTemplate name entryL input ∈ K

/-- The frozen continuation-context weakening and permutation for unchanged contracts. -/
def LocalTargets.Incl (available required : LocalTargets) : Prop :=
  required ⊆ available

/-!
Supported instances of the [published type and context rules](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=10).
The semantic rules are frozen in
[type.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L520-634)
and [type_context.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L165-223).
-/

mutual
  /-- Subtyping of represented layouts. Aggregate witnesses match fields
  or variants in order. Unit insertion is the frozen product unit law. -/
  inductive LayoutIncl : Layout → Layout → Prop where
    | refl (ty : Layout) : LayoutIncl ty ty
    | trans {a b c} : LayoutIncl a b → LayoutIncl b c → LayoutIncl a c
    | product {source target} : LayoutsIncl source target → LayoutIncl (.product source) (.product target)
    | sum {source target} : LayoutsIncl source target → LayoutIncl (.sum source) (.sum target)
    | packUnit (ty : Layout) : LayoutIncl ty (.product [.unit, ty])
    | unpackUnit (ty : Layout) : LayoutIncl (.product [.unit, ty]) ty

  /-- One layout inclusion at each position of an aggregate. -/
  inductive LayoutsIncl : List Layout → List Layout → Prop where
    | nil : LayoutsIncl [] []
    | cons {a b source target} : LayoutIncl a b → LayoutsIncl source target →
        LayoutsIncl (a :: source) (b :: target)
end

/-- Mutual syntactic inclusion, the published pointee premise for a unique reference. -/
abbrev LayoutEq (a b : Layout) : Prop := LayoutIncl a b ∧ LayoutIncl b a

mutual
  /-- Structural subtyping of finite types from appendix §1.4.4.
  Unique references use both pointee directions, regardless of depth. -/
  inductive CoreSubtype (L : LocalCtx) (E : ExternalCtx) : CoreType → CoreType → Prop where
    | refl (ty : CoreType) : CoreSubtype L E ty ty
    | trans {a b c} : CoreSubtype L E a b → CoreSubtype L E b c → CoreSubtype L E a c
    | layout {a b} : LayoutIncl a b → CoreSubtype L E (.layout a) (.layout b)
    | owned (n : Nat) {a b} : CoreSubtype L E a b → CoreSubtype L E (.owned n a) (.owned n b)
    | shared {a b source target} : LifetimeInclusion L E target source → CoreSubtype L E a b →
        CoreSubtype L E (.shared source a) (.shared target b)
    | unique {a b source target} : LifetimeInclusion L E target source →
        CoreSubtype L E a b → CoreSubtype L E b a →
        CoreSubtype L E (.unique source a) (.unique target b)
    | recursive {a b : RecursiveBody} (guardA : a.Guarded) (guardB : b.Guarded) :
        RecursiveBody.Subtype L E .positive a b → CoreSubtype L E (.recursive a guardA) (.recursive b guardB)
    | foldRec (body : RecursiveBody) (guarded : body.Guarded) :
        CoreSubtype L E (unfoldBody (.recursive body guarded) body) (.recursive body guarded)
    | unfoldRec (body : RecursiveBody) (guarded : body.Guarded) :
        CoreSubtype L E (.recursive body guarded) (unfoldBody (.recursive body guarded) body)
    | product {sources bs} : CoreSubtypes L E sources bs → CoreSubtype L E (.product sources) (.product bs)
    | sum {sources bs} : CoreSubtypes L E sources bs → CoreSubtype L E (.sum sources) (.sum bs)

  /-- Paired field or variant witnesses in source order. -/
  inductive CoreSubtypes (L : LocalCtx) (E : ExternalCtx) : List CoreType → List CoreType → Prop where
    | nil : CoreSubtypes L E [] []
    | cons {a b sources bs} : CoreSubtype L E a b → CoreSubtypes L E sources bs →
        CoreSubtypes L E (a :: sources) (b :: bs)
end

/-- At each target instantiation, select the source's lifetime arguments.
Indices can be repeated, permuted, or replaced with fixed lifetimes. -/
inductive SignatureSelection {n : Nat} :
    FunctionScheme n → FunctionScheme n → Type where
  | fixed {source : FunctionSignature n} (target : FunctionScheme n) : SignatureSelection (.fixed source) target
  | fromFixed {m : Nat} {source : FunctionSignature n (.indexed m)} {target : FunctionSignature n}
      (selected : Vector Lft m) : SignatureSelection (.forLifetimes source) (.fixed target)
  | indexed {m p : Nat} {source : FunctionSignature n (.indexed m)}
      {target : FunctionSignature n (.indexed p)} (indices : Vector (LifetimeRef p) m) :
      SignatureSelection (.forLifetimes source) (.forLifetimes target)

def SignatureSelection.select {n : Nat} {source target : FunctionScheme n}
    (selection : SignatureSelection source target) : target.Parameter → source.Parameter :=
  match selection with
  | .fixed _ => fun _ => ()
  | .fromFixed selected => fun _ => selected
  | .indexed indices => fun chosen => indices.map (LifetimeRef.resolve chosen)

/-- The existing layout and unique positions are data types as well. -/
def SignatureArgument.dataType : FunctionArgument → Option CoreType
  | .owned ty => some (.layout ty)
  | .unique κ ty => some (.unique κ (.layout ty))
  | .core ty => some ty.toCore
  | .scopedPayload payload => scopedDataCore payload
  | .callback _ => none

mutual
  /-- Structural subtyping of data and function contracts in boxed
  argument and result positions. -/
  inductive ArgumentSubtype (L : LocalCtx) : ExternalCtx → FunctionArgument → FunctionArgument → Prop where
    | refl {E : ExternalCtx} (ty : FunctionArgument) : ArgumentSubtype L E ty ty
    | data {E : ExternalCtx} {source target : FunctionArgument} {a b : CoreType}
        (src : source.dataType = some a) (dst : target.dataType = some b)
        (sub : CoreSubtype L E a b) : ArgumentSubtype L E source target
    | callback {E : ExternalCtx} {source target : CallbackScheme}
        (arity : source.arity = target.arity)
        (sub : FunctionSubtype L E (arity ▸ source.toScheme) target.toScheme) :
        ArgumentSubtype L E (.callback source) (.callback target)

  /-- Pair boxed arguments in vector order. -/
  inductive ArgumentSubtypes (L : LocalCtx) : ExternalCtx → List FunctionArgument → List FunctionArgument → Prop where
    | nil {E : ExternalCtx} : ArgumentSubtypes L E [] []
    | cons {E : ExternalCtx} {a b : FunctionArgument} {as₁ as₂ : List FunctionArgument}
        (head : ArgumentSubtype L E a b) (tail : ArgumentSubtypes L E as₁ as₂) :
        ArgumentSubtypes L E (a :: as₁) (b :: as₂)

  /-- Specialize the source binder, then check its external assumptions,
  contravariant inputs and covariant result under the target contract. -/
  inductive FunctionSubtype (L : LocalCtx) : ExternalCtx →
      {n : Nat} → FunctionScheme n → FunctionScheme n → Prop where
    | variance {E : ExternalCtx} {n : Nat} {source target : FunctionScheme n}
        (selection : SignatureSelection source target)
        (constraints : ∀ (chosen : target.Parameter) (call : Lft),
          let src := source.instantiate (selection.select chosen)
          CallOutlives L (E ++ (target.instantiate chosen).external call) (src.external call))
        (inputs : ∀ (chosen : target.Parameter) (call : Lft),
          let src := source.instantiate (selection.select chosen)
          let dst := target.instantiate chosen
          ArgumentSubtypes L (E ++ dst.external call) dst.args.toList src.args.toList)
        (result : ∀ (chosen : target.Parameter) (call : Lft),
          let src := source.instantiate (selection.select chosen)
          let dst := target.instantiate chosen
          ArgumentSubtype L (E ++ dst.external call) src.result dst.result) :
        FunctionSubtype L E source target
    | recursiveCallable {E : ExternalCtx} {scope binders n : Nat} {env : Vector Lft scope}
        {args₁ args₂ : ScopedArguments (scope + binders) n} {result₁ result₂ : ScopedType (scope + binders)}
        {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))} :
        ScopedType.Subtype L ⟨[], []⟩ env E .positive
          (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂) →
        FunctionSubtype L E
          (.recursiveCallable ⟨scope, env, binders, args₁, result₁, edges₁⟩)
          (.recursiveCallable ⟨scope, env, binders, args₂, result₂, edges₂⟩)
    | specializeRecursiveCallable {E : ExternalCtx} {n : Nat} {source target : RecursiveCallable n} :
        RecursiveCallable.Specializes L E source target →
        FunctionSubtype L E (.recursiveCallable source) (.recursiveCallable target)
    | refl {E : ExternalCtx} {n : Nat} (scheme : FunctionScheme n) : FunctionSubtype L E scheme scheme
    | trans {E : ExternalCtx} {n : Nat} {a b c : FunctionScheme n} :
        FunctionSubtype L E a b → FunctionSubtype L E b c → FunctionSubtype L E a c
end

/-- Reference modes of the published F-case-bor rule. -/
inductive BorrowKind where
  | unique
  | shared

def BorrowKind.slot (kind : BorrowKind) (κ : Lft) (ty : Layout) : Slot :=
  match kind with
  | .unique => .unique κ ty
  | .shared => .shared κ ty

def BorrowKind.nestedSlot (kind : BorrowKind) (κ : Lft) (pointer : NestedPointer) : Slot :=
  match kind with
  | .unique => .uniqueNested κ pointer
  | .shared => .sharedNested κ pointer

/-- The full type of a unique or shared view. -/
def BorrowKind.type (kind : BorrowKind) (κ : Lft) (ty : CoreType) : CoreType :=
  match kind with
  | .unique => .unique κ ty
  | .shared => .shared κ ty

/-- Preserve the legacy slots for their shapes and use the general hasty
slot for other pointees. A returned pointer view can feed another load. -/
def BorrowKind.coreSlot (kind : BorrowKind) (κ : Lft) : CoreType → Slot
  | .layout ty => kind.slot κ ty
  | .owned n ty => kind.nestedSlot κ (.ownedType n ty)
  | .unique inner ty => kind.nestedSlot κ (.uniqueType inner ty)
  | ty => .typed (kind.type κ ty)

/-- Inclusion of slots at a fixed path. The same witnesses are used in
ordinary type contexts and contravariant continuation contracts. -/
inductive ContinuationSlotIncl (L : LocalCtx) (E : ExternalCtx) : Slot → Slot → Prop where
  | refl (slot : Slot) : ContinuationSlotIncl L E slot slot
  | trans {source middle target} : ContinuationSlotIncl L E source middle →
      ContinuationSlotIncl L E middle target → ContinuationSlotIncl L E source target
  | typed {a b} (sub : CoreSubtype L E a b) :
      ContinuationSlotIncl L E (.typed a) (.typed b)
  | wholeType {a b} (sub : CoreSubtype L E a b) :
      ContinuationSlotIncl L E (.whole (Contents.ofCore a)) (.whole (Contents.ofCore b))
  | borrowedType (kind : BorrowKind) {a b source target}
      (sub : CoreSubtype L E (kind.type source a) (kind.type target b)) :
      ContinuationSlotIncl L E (kind.coreSlot source a) (kind.coreSlot target b)
  | function {n : Nat} {source target : FunctionScheme n} (sub : FunctionSubtype L E source target) :
      ContinuationSlotIncl L E (.function source) (.function target)
  | boxedFunction {source target : CallbackScheme}
      (sub : ArgumentSubtype L E (.callback source) (.callback target)) :
      ContinuationSlotIncl L E (.whole (.callback source)) (.whole (.callback target))
  | value {source target} (sub : LayoutIncl source target) :
      ContinuationSlotIncl L E (.value source) (.value target)
  | whole {source target} (sub : LayoutIncl source target) :
      ContinuationSlotIncl L E (.whole (.initialized source)) (.whole (.initialized target))
  | slice (allocation : Nat) {source target} (sub : LayoutIncl source target) :
      ContinuationSlotIncl L E (.slice allocation (.initialized source))
        (.slice allocation (.initialized target))
  | packUnit (ty : Layout) :
      ContinuationSlotIncl L E (.whole (.initialized ty))
        (.whole (.initialized (.product [.unit, ty])))
  | unique (ty : Layout) {source target : Lft} (incl : LifetimeInclusion L E target source) :
      ContinuationSlotIncl L E (.unique source ty) (.unique target ty)
  | uniqueInvariant {a b : Layout} {source target : Lft}
      (incl : LifetimeInclusion L E target source) (same : LayoutEq a b) :
      ContinuationSlotIncl L E (.unique source a) (.unique target b)
  | boxedUnique {a b : Layout} {source target : Lft}
      (incl : LifetimeInclusion L E target source) (same : LayoutEq a b) :
      ContinuationSlotIncl L E (.whole (.unique source a)) (.whole (.unique target b))
  | shared (ty : Layout) {source target : Lft} (incl : LifetimeInclusion L E target source) :
      ContinuationSlotIncl L E (.shared source ty) (.shared target ty)
  | sharedCovariant {a b : Layout} {source target : Lft}
      (incl : LifetimeInclusion L E target source) (sub : LayoutIncl a b) :
      ContinuationSlotIncl L E (.shared source a) (.shared target b)
  /-- Transport the death witness in the opposite direction to a live reference. -/
  | blockedBox (ty : Layout) {source target : Lft} (incl : LifetimeInclusion L E source target) :
      ContinuationSlotIncl L E (.blockedBox source ty) (.blockedBox target ty)

/-- Framed slots can be converted individually. Template and Boolean
contracts can be carried through consequence by exact membership. -/
def LocalTargets.Consequence (available offered : LocalTargets) (E : ExternalCtx := []) : Prop :=
  ∀ target ∈ offered, match target.contract with
  | .fixed (.framed slots frame) =>
    ∃ expected : Vector Slot target.arity, available.Lookup target.name target.entryL expected frame ∧
      List.Forall₂ (ContinuationSlotIncl target.entryL E) slots.toList expected.toList
  | _ => target ∈ available

/-- A frozen F-call target takes one value under the caller's restored
local lifetime context. Its resources are indexed by that value. -/
inductive CallTarget (ret : String) (returnL : LocalCtx) (returnTy : FunctionArgument) (K : LocalTargets) :
    String → LocalCtx → ContextTemplate 1 → Prop where
  | lexical {label L slot frame} (lookup : K.Lookup label L #v[slot] frame) :
      CallTarget ret returnL returnTy K label L (.single slot frame)
  | template {label L input} (lookup : K.LookupTemplate label L input) :
      CallTarget ret returnL returnTy K label L input
  | outer : CallTarget ret returnL returnTy K ret returnL (.single (.whole returnTy.contents))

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

/-- Slots that supply the Copy ownership law without opening a borrow. -/
inductive CopySlot : Slot → Prop where
  | value (ty : Layout) : CopySlot (.value ty)
  | function {n : Nat} (scheme : FunctionScheme n) : CopySlot (.function scheme)
  | shared (κ : Lft) (ty : Layout) : CopySlot (.shared κ ty)
  | sharedNested (κ : Lft) (pointer : NestedPointer) : CopySlot (.sharedNested κ pointer)

/-- Syntax-only inclusion of ordered type contexts. The rules preserve
paths unless they compute the published field offsets of a product. -/
inductive ContextIncl (L : LocalCtx) (E : ExternalCtx) : Context → Context → Prop where
  | perm {T U} (order : T.Perm U) : ContextIncl L E T U
  | trans {T U V} : ContextIncl L E T U → ContextIncl L E U V → ContextIncl L E T V
  | drop (entry : Expr × Slot) : ContextIncl L E [entry] []
  | frame (suffix : Context) {T U} : ContextIncl L E T U →
      ContextIncl L E (T ++ suffix) (U ++ suffix)
  | slot (p : Expr) {source target} : ContinuationSlotIncl L E source target →
      ContextIncl L E [(p, source)] [(p, target)]
  | copy (p : Expr) {slot : Slot} : CopySlot slot →
      ContextIncl L E [(p, slot)] [(p, slot), (p, slot)]
  | product {T U} : ProductContext T U → ContextIncl L E T U
  | splitUnique (p : Expr) (κ : Lft) (fields : List Layout) :
      ContextIncl L E [(p, .unique κ (.product fields))] (productUniqueParts p κ fields 0)
  | mergeUnique (p : Expr) (κ : Lft) (fields : List Layout) (nonempty : fields ≠ []) :
      ContextIncl L E (productUniqueParts p κ fields 0) [(p, .unique κ (.product fields))]
  | splitShared (p : Expr) (κ : Lft) (fields : List Layout) :
      ContextIncl L E [(p, .shared κ (.product fields))] (productSharedParts p κ fields 0)
  | mergeShared (p : Expr) (κ : Lft) (fields : List Layout) (nonempty : fields ≠ []) :
      ContextIncl L E (productSharedParts p κ fields 0) [(p, .shared κ (.product fields))]
  | borrow (p : Expr) (κ : Lft) (ty : Layout) :
      ContextIncl L E [(p, .whole (.initialized ty))] [(p, .unique κ ty), (p, .blockedBox κ ty)]
  | share (p : Expr) (κ : Lft) (ty : Layout) (live : CallLifetime L κ E) :
      ContextIncl L E [(p, .unique κ ty)] [(p, .shared κ ty)]
  | borrowNested (p : Expr) (κ : Lft) (pointer : NestedPointer) :
      ContextIncl L E [(p, .whole pointer.contents)]
        [(p, .uniqueNested κ pointer), (p, .blockedNestedBox κ pointer)]
  | shareNested (p : Expr) (κ : Lft) (pointer : NestedPointer) (live : CallLifetime L κ E) :
      ContextIncl L E [(p, .uniqueNested κ pointer)] [(p, .sharedNested κ pointer)]
  | reborrow (p : Expr) (ty : Layout) {short long : Lft} (incl : LifetimeInclusion L E short long) :
      ContextIncl L E [(p, .unique long ty)] [(p, .unique short ty), (p, .blockedUnique short long ty)]

  /-- The frozen shared reborrow blocks the original at its own lifetime. -/
  | reborrowShared (p : Expr) (ty : Layout) {short long : Lft} (incl : LifetimeInclusion L E short long) :
      ContextIncl L E [(p, .shared long ty)] [(p, .shared short ty), (p, .blockedShared long ty)]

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

/-- A borrowed branch uses the selected payload at offset one or retains
the whole sum view. The remaining slots stay in their original order. -/
def borrowCaseContext (kind : BorrowKind) (p : Expr) (κ : Lft)
    (variants : List Layout) (payload : Layout) (rest : Context) : CaseMode → Context
  | .split => (sumPayloadPath p, kind.slot κ payload) :: rest
  | .whole => (p, kind.slot κ (.sum variants)) :: rest

/-- Install the child's local return continuation. It frees the returned box
and terminates the child with poison. -/
def forkChild (ret : String) (size : Nat) (body : Expr) : Expr :=
  .letCont (.named ret) [.named "result"]
    (.letIn .anon (deleteExpr (size : Int) (.var "result")) (.lit .poison)) body

/-- An instruction returns its retained paths in order, then optionally owns
the value returned by the instruction. -/
structure InstructionOutput where
  retained : Context
  result : Option Slot

/-- The syntactic context exposed to the body of a named let. -/
def InstructionOutput.bind (output : InstructionOutput) (x : String) : Context :=
  output.retained ++ output.result.toList.map (fun slot => (Expr.var x, slot))

/-- Preserve an ordered context at its lexical paths in an instruction postcondition. -/
def capturedOutput (T : Context) : ContextTemplate 1 :=
  T.map fun (path, slot) => (.capture path, slot)

/-- The existing retained context and optional result are a template instance. -/
def InstructionOutput.toTemplate (output : InstructionOutput) : ContextTemplate 1 :=
  capturedOutput output.retained ++ output.result.toList.map (fun slot => (.argument 0, slot))

/-- The Boolean at the let-bound result refines which continuation input is
required. Each arm checks inclusion at the target's entry lifetimes. -/
structure BoolResultJump (scope : List String) (current entryL : LocalCtx) (E : ExternalCtx)
    (targets : LocalTargets) (output : ContextTemplate 1) (rest : Context) (x label : String)
    {n : Nat} (position : Fin n) (branches : Bool → ContextTemplate n) (paths : Vector Expr n) : Prop where
  boolean : (TemplatePath.argument 0, Slot.value .boolean) ∈ output
  resultPath : paths[position.val] = .var x
  arguments : ∀ i : Fin n, JumpArgument (x :: scope) (output.plug #v[.var x] ++ rest) paths[i.val]
  targetBound : label ∈ scope
  target : LocalTarget.selectBool label entryL position branches ∈ targets
  lifetimes : LocalLifetimeIncl current entryL
  take : ∀ b : Bool, ContextIncl entryL E (output.plug #v[.var x] ++ rest) ((branches b).plug paths)

/-- Syntax-only judgment for the frozen returning instructions. The input
list is in operand order and every layout or access premise is syntactic. -/
inductive PrimitiveInstruction (scope : List String) (L : LocalCtx) (E : ExternalCtx) :
    Context → Expr → InstructionOutput → Prop where
  | new (n : Nat) :
      PrimitiveInstruction scope L E [] (newExpr (n : Int)) ⟨[], some (.whole (.uninit n))⟩
  | intLiteral (z : Int) :
      PrimitiveInstruction scope L E [] (.lit (.int z)) ⟨[], some (.value .integer)⟩
  | boolLiteral (b : Bool) :
      PrimitiveInstruction scope L E [] (Typing.boolLiteral b).toExpr ⟨[], some (.value .boolean)⟩
  | path {p : Expr} {slot : Slot} (bound : PathBound scope p) (hasty : slot.isHasty) :
      PrimitiveInstruction scope L E [(p, slot)] p ⟨[], some slot⟩
  | intOp {p q : Expr} (op : IntOp) (left : PathBound scope p) (right : PathBound scope q) :
      PrimitiveInstruction scope L E [(p, .value .integer), (q, .value .integer)] (.binOp op.binOp p q)
        ⟨[], some (.value (intOpLayout op))⟩
  | delete {p : Expr} (ty : Contents) (bound : PathBound scope p) :
      PrimitiveInstruction scope L E [(p, .whole ty)] (deleteExpr (ty.width : Int) p) ⟨[], none⟩
  | assign {dst src dstIn dstOut slot ty} (value : Boxable slot ty)
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess L E dstIn ty dstOut) :
      PrimitiveInstruction scope L E [(dst, dstIn), (src, slot)] (.write .na1 dst src) ⟨[(dst, dstOut)], none⟩
  | deref {p slot ty srcIn srcOut} (value : Boxable slot ty) (bound : PathBound scope p)
      (read : ReadAccess L E srcIn ty srcOut) :
      PrimitiveInstruction scope L E [(p, srcIn)] (.read .na1 p) ⟨[(p, srcOut)], some slot⟩
  /-- Frozen S-deref-bor-own. The input view is consumed. The final
  continuation may still use any separately extracted shared copy. -/
  | derefCoreOwner {p κ allocation} {ty : CoreType} (kind : BorrowKind)
      (bound : PathBound scope p) (live : CallLifetime L κ E) :
      PrimitiveInstruction scope L E [(p, kind.nestedSlot κ (.ownedType allocation ty))] (.read .na1 p)
        ⟨[], some (kind.coreSlot κ ty)⟩
  /-- Frozen S-deref-bor-bor. The inner pointer is unique, and the outer
  lifetime must be included in the inner lifetime. -/
  | derefCoreUnique {p outer inner} {ty : CoreType} (kind : BorrowKind)
      (bound : PathBound scope p) (live : CallLifetime L outer E)
      (incl : LifetimeInclusion L E outer inner) :
      PrimitiveInstruction scope L E [(p, kind.nestedSlot outer (.uniqueType inner ty))] (.read .na1 p)
        ⟨[], some (kind.coreSlot outer ty)⟩
  | memcpy {dst src dstIn dstOut srcIn srcOut ty}
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess L E dstIn ty dstOut) (read : ReadAccess L E srcIn ty srcOut) :
      PrimitiveInstruction scope L E [(dst, dstIn), (src, srcIn)]
        (memcpyExpr dst (.lit (.int ty.width)) src) ⟨[(dst, dstOut), (src, srcOut)], none⟩
  | sumUnit {dst dstIn dstOut variants} {tag : Nat} (bound : PathBound scope dst)
      (lookup : variants[tag]? = some .unit)
      (write : WriteAccess L E dstIn (.initialized (.sum variants)) dstOut) :
      PrimitiveInstruction scope L E [(dst, dstIn)] (sumUnitExpr (tag : Int) dst) ⟨[(dst, dstOut)], none⟩
  /-- The frozen unit injection for a sum with general finite payload types. -/
  | coreSumUnit {dst dstIn dstOut variants} {tag : Nat} (bound : PathBound scope dst)
      (lookup : variants[tag]? = some (.layout .unit))
      (write : WriteAccess L E dstIn (.typed (.sum variants)) dstOut) :
      PrimitiveInstruction scope L E [(dst, dstIn)] (sumUnitExpr (tag : Int) dst) ⟨[(dst, dstOut)], none⟩
  | sumAssign {dst src dstIn dstOut slot payload variants} {tag : Nat}
      (value : Boxable slot (.initialized payload))
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (lookup : variants[tag]? = some payload)
      (write : WriteAccess L E dstIn (.initialized (.sum variants)) dstOut) :
      PrimitiveInstruction scope L E [(dst, dstIn), (src, slot)] (sumAssignExpr (tag : Int) dst src)
        ⟨[(dst, dstOut)], none⟩
  | sumMemcpy {dst src dstIn dstOut srcIn srcOut payload variants} {tag : Nat}
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (lookup : variants[tag]? = some payload)
      (write : WriteAccess L E dstIn (.initialized (.sum variants)) dstOut)
      (read : ReadAccess L E srcIn (.initialized payload) srcOut) :
      PrimitiveInstruction scope L E [(dst, dstIn), (src, srcIn)]
        (sumMemcpyExpr (tag : Int) (payload.width : Int) dst src) ⟨[(dst, dstOut), (src, srcOut)], none⟩

theorem PrimitiveInstruction.derefBorrowedOwner {scope L E p κ allocation ty} (kind : BorrowKind)
    (bound : PathBound scope p) (live : CallLifetime L κ E) :
    PrimitiveInstruction scope L E [(p, kind.nestedSlot κ (.owned allocation ty))] (.read .na1 p)
      ⟨[], some (kind.slot κ ty)⟩ :=
  .derefCoreOwner (ty := .layout ty) kind bound live

theorem PrimitiveInstruction.derefBorrowedUnique {scope L E p outer inner ty} (kind : BorrowKind)
    (bound : PathBound scope p) (live : CallLifetime L outer E) (incl : LifetimeInclusion L E outer inner) :
    PrimitiveInstruction scope L E [(p, kind.nestedSlot outer (.unique inner ty))] (.read .na1 p)
      ⟨[], some (kind.slot outer ty)⟩ :=
  .derefCoreUnique (ty := .layout ty) kind bound live incl

/-- A captured path is visible outside the function's binders and
supplies both of the frozen capture traits. -/
structure CaptureContext (scope : List String) (input : Context) : Prop where
  paths : ∀ entry ∈ input, PathBound scope entry.1
  copy : ∀ entry ∈ input, CopySlot entry.2
  send : ∀ entry ∈ input, SendSlot entry.2

/-- A source function instruction with guarded, named self and an ordered
parameter vector. The caller supplies the capture context separately. -/
structure FunctionIntro (arity : Nat) where
  self : String
  ret : String
  params : Vector String arity
  scheme : FunctionScheme arity
  body : Expr

def FunctionIntro.binders {n : Nat} (intro : FunctionIntro n) : List String :=
  intro.self :: intro.ret :: intro.params.toList

def FunctionIntro.bodyScope {n : Nat} (intro : FunctionIntro n) (scope : List String) : List String :=
  intro.self :: intro.ret :: (intro.params.toList ++ visibleScope scope intro.binders)

def FunctionIntro.bodyContext {n : Nat} (intro : FunctionIntro n) (signature : FunctionSignature n)
    (captures : Context) : Context :=
  (.var intro.self, .function intro.scheme) :: (argumentContext intro.params signature.slots ++ captures)

def FunctionIntro.expr {n : Nat} (intro : FunctionIntro n) : Expr :=
  .recursive (.named intro.self) (.named intro.ret :: intro.params.toList.map Binder.named) intro.body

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
  /-- Frozen F-let, with independently derivable instruction inputs and outputs. -/
  | letInstr {ret returnL returnTy external current localCont scope T input rest output x rhs next}
      (instr : PrimitiveInstruction scope current external input rhs output)
      (fresh : x ∉ scope) (take : ExtractInputs T input rest)
      (tail : Body ret returnL (x :: scope) (output.bind x ++ rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) rhs next) localCont current returnTy external
  /-- Bind a separately checked S-fn using the same context extraction as F-let. -/
  | letFunctionInstr {ret returnL returnTy external current localCont scope T input rest x next n}
      (intro : FunctionIntro n) (distinct : intro.params.toList.Nodup)
      (returnFresh : intro.ret ∉ intro.params.toList) (selfFresh : intro.self ∉ intro.ret :: intro.params.toList)
      (captures : CaptureContext (visibleScope scope intro.binders) input)
      (callee : ∀ (selected : intro.scheme.Parameter) (call : Lft),
        let signature := intro.scheme.instantiate selected
        Body intro.ret [(call, [])] (intro.bodyScope scope) (intro.bodyContext signature input) intro.body
          [] [(call, [])] signature.result (signature.external call))
      (fresh : x ∉ scope) (take : ExtractInputs T input rest)
      (tail : Body ret returnL (x :: scope) ((.var x, .function intro.scheme) :: rest) next localCont
        current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) intro.expr next) localCont current returnTy external
  /-- Frozen sequencing for an instruction whose output is independent of its result. -/
  | seqInstr {ret returnL returnTy external current localCont scope T input rest output rhs next}
      (instr : PrimitiveInstruction scope current external input rhs ⟨output, none⟩)
      (take : ExtractInputs T input rest)
      (tail : Body ret returnL scope (output ++ rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon rhs next) localCont current returnTy external
  /-- Frozen C-perm preserves the exact context entries. -/
  | permute {ret returnL returnTy external current localCont scope T U e}
      (perm : T.Perm U) (tail : Body ret returnL scope U e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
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
  /-- Frozen F-case-bor. One index selects the payload, branch, and whether
  the branch receives that payload view or the original sum view. -/
  | caseBorrow {ret returnL returnTy external current localCont scope T rest p κ variants}
      (kind : BorrowKind) (arms : List (Expr × CaseMode))
      (bound : PathBound scope p) (live : CallLifetime current κ external)
      (take : Extract p (kind.slot κ (.sum variants)) T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload → arms[i]? = some (e, mode) →
        Body ret returnL scope (borrowCaseContext kind p κ variants payload rest mode) e
          localCont current returnTy external) :
      Body ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst)) localCont current returnTy external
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
  /-- [Frozen F-consequence](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11).
  Type-context conversion runs at the caller's local context, then the tail uses
  the permuted lifetime context. -/
  | consequence {ret returnL returnTy external current entryL localCont offered scope T U e}
      (lifetimes : LocalLifetimeIncl current entryL)
      (continuations : LocalTargets.Consequence localCont offered external)
      (resources : ContextIncl current external T U)
      (tail : Body ret returnL scope U e offered entryL returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- The continuation-context component of frozen F-consequence. -/
  | contContext {ret returnL returnTy external current localCont required scope T e} (incl : LocalTargets.Incl localCont required)
      (tail : Body ret returnL scope T e required current returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Frozen consequence with contravariant local continuation inputs. -/
  | contConsequence {ret returnL returnTy external current localCont offered scope T e}
      (incl : LocalTargets.Consequence localCont offered external)
      (tail : Body ret returnL scope T e offered current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external
  /-- Reorder the complete local lifetime context before the body. -/
  | lifetimeContext {ret returnL returnTy external current required localCont scope T e} (incl : LocalLifetimeIncl current required)
      (tail : Body ret returnL scope T e localCont required returnTy external) : Body ret returnL scope T e localCont current returnTy external
  /-- Frozen F-equalize consumes a singleton-parent local entry before checking
  the same body with the two directed external edges. -/
  | equalizeLifetime {ret returnL returnTy external current localCont scope T e κ parent}
      (tail : Body ret returnL scope T e localCont current returnTy (equalizedExternal external κ parent)) :
      Body ret returnL scope T e localCont ((κ, [parent]) :: current) returnTy external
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

  /-- Frozen nonrecursive continuation definition with a structural input
  context. Only the remainder sees the new target. -/
  | letContWithContract {ret returnL returnTy external current entryL localCont n scope T label cont next}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ path ∈ contract.captures, PathBound scope path)
      (continuation : Body ret returnL (params.toList ++ scope) (contract.bind params)
        cont localCont entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, contract⟩ :: localCont)
        current returnTy external) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont current returnTy external
  /-- Ordered input contract for frozen
  [`type_cont`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L28-43).
  The recursive body and the remainder see the same self target. -/
  | letContRecWithContract {ret returnL returnTy external current entryL localCont n scope T label cont next}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ path ∈ contract.captures, PathBound scope path)
      (continuation : Body ret returnL (label :: (params.toList ++ scope)) (contract.bind params)
        cont (⟨label, entryL, n, contract⟩ :: localCont) entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, contract⟩ :: localCont)
        current returnTy external) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont current returnTy external

  /-- The continuation branches on its actual Boolean formal. Each
  branch has its own resource template and the same guarded self contract. -/
  | letContRecSelect {ret returnL returnTy external current entryL localCont n scope T label next}
      (params : Vector String n) (position : Fin n) (branches : Bool → ContextTemplate n)
      (arms : Bool → Expr)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ path ∈ (TargetContract.selectBool position branches).captures, PathBound scope path)
      (continuation : ∀ b : Bool, Body ret returnL (label :: (params.toList ++ scope))
        ((branches b).plug (params.map Expr.var)) (arms b)
        (LocalTarget.selectBool label entryL position branches :: localCont) entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next
        (LocalTarget.selectBool label entryL position branches :: localCont) current returnTy external) :
      Body ret returnL scope T
        (.letCont (.named label) (params.toList.map Binder.named)
          (.case (.var params[position.val]) [arms false, arms true]) next)
        localCont current returnTy external

  /-- Bind a Boolean instruction result and pass that very value to a
  selected target. Both input refinements are checked in source syntax. -/
  | letJumpSelect {ret returnL returnTy external current entryL localCont n scope T input rest output x rhs label}
      {position : Fin n} {branches : Bool → ContextTemplate n} (paths : Vector Expr n)
      (instruction : PrimitiveInstruction scope current external input rhs output)
      (fresh : x ∉ scope) (extract : ExtractInputs T input rest)
      (jump : BoolResultJump scope current entryL external localCont output.toTemplate rest x label
        position branches paths) :
      Body ret returnL scope T (.letIn (.named x) rhs (.app (.var label) paths.toList))
        localCont current returnTy external

  /-- A selected jump reifies its Boolean tag as an actual literal operand
  and checks inclusion against only that branch's instantiated context. -/
  | jumpSelect {ret returnL returnTy external current entryL localCont n scope T label}
      {position : Fin n} {branches : Bool → ContextTemplate n}
      (paths : Vector Expr n) (choice : Bool)
      (tag : paths[position.val] = (boolLiteral choice).toExpr)
      (arguments : ∀ i : Fin n, JumpArgument scope T paths[i.val])
      (targetBound : label ∈ scope)
      (target : LocalTarget.selectBool label entryL position branches ∈ localCont)
      (lifetimes : LocalLifetimeIncl current entryL)
      (take : ContextIncl entryL external T ((branches choice).plug paths)) :
      Body ret returnL scope T (.app (.var label) paths.toList) localCont current returnTy external

  /-- Instantiate an in-scope continuation's resource demand at the actual
  jump paths, checking inclusion at its declared entry lifetimes as in frozen
  [`type_jump`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26). -/
  | jumpTemplate {ret returnL returnTy external current entryL localCont n scope T label}
      {input : ContextTemplate n} (paths : Vector Expr n)
      (arguments : ∀ i : Fin n, JumpArgument scope T paths[i.val])
      (targetBound : label ∈ scope) (target : LocalTargets.LookupTemplate localCont label entryL input)
      (lifetimes : LocalLifetimeIncl current entryL)
      (take : ContextIncl entryL external T (input.plug paths)) :
      Body ret returnL scope T (.app (.var label) paths.toList) localCont current returnTy external

  /-- Frozen jump to a lexical local target, with the full ordered input context. -/
  | jumpLocal {ret returnL returnTy external current entryL localCont n scope T label} {slots : Vector Slot n} (args : Vector String n)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (targetBound : label ∈ scope) (target : LocalTargets.Lookup localCont label entryL slots)
      (lifetimes : LocalLifetimeIncl current entryL)
      (take : ExtractInputs T (argumentContext args slots)) :
      Body ret returnL scope T (.app (.var label) (args.toList.map Expr.var)) localCont current returnTy external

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

  /-- Frozen [F-call](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L345-362)
  checks the result and the residual ownership against the target's
  instantiated context template. -/
  | callTemplate {ret returnL returnTy external current localCont n scope T rest fn label resultName input}
      (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector Expr n)
      (fnBound : PathBound scope fn) (bound : ∀ p ∈ args.toList, PathBound scope p)
      (targetBound : label ∈ scope) (unshadowed : label ≠ "_r") (resultFresh : resultName ∉ scope)
      (known : (fn, .function scheme) ∈ T)
      (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
      (borrowsLive : CallBorrowLifetimes current external (scheme.instantiate selected).borrowLifetimes)
      (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
      (take : ExtractInputs T (pathArgumentContext args (scheme.instantiate selected).slots) rest)
      (target : CallTarget ret returnL returnTy localCont label current input)
      (result : ContextIncl current external
        ((.var resultName, .whole (scheme.instantiate selected).result.contents) :: rest)
        (input.plug #v[.var resultName])) :
      Body ret returnL scope T (Typing.callTo fn args.toList (.var label)) localCont current returnTy external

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
      (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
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

/-- Independent instruction derivations include the nonrecursive
primitive rules and S-fn, whose premise is a source body derivation. -/
inductive Instruction (scope : List String) (L : LocalCtx) (E : ExternalCtx) :
    Context → Expr → InstructionOutput → Prop where
  | primitive {input rhs output} (derivation : PrimitiveInstruction scope L E input rhs output) :
      Instruction scope L E input rhs output
  /-- Published S-fn and frozen `type_rec`. Function creation consumes its
  capture input; Copy can supply another occurrence to the caller's frame. -/
  | function {input n} (intro : FunctionIntro n) (distinct : intro.params.toList.Nodup)
      (returnFresh : intro.ret ∉ intro.params.toList) (selfFresh : intro.self ∉ intro.ret :: intro.params.toList)
      (captures : CaptureContext (visibleScope scope intro.binders) input)
      (callee : ∀ (selected : intro.scheme.Parameter) (call : Lft),
        let signature := intro.scheme.instantiate selected
        Body intro.ret [(call, [])] (intro.bodyScope scope) (intro.bodyContext signature input) intro.body
          [] [(call, [])] signature.result (signature.external call)) :
      Instruction scope L E input intro.expr ⟨[], some (.function intro.scheme)⟩

/-- The common F-let interface for independent instructions. -/
theorem Body.letInstruction {ret returnL returnTy external current localCont scope T input rest output x rhs next}
    (instr : Instruction scope current external input rhs output)
    (fresh : x ∉ scope) (take : ExtractInputs T input rest)
    (tail : Body ret returnL (x :: scope) (output.bind x ++ rest) next localCont current returnTy external) :
    Body ret returnL scope T (.letIn (.named x) rhs next) localCont current returnTy external := by
  cases instr with
  | primitive derivation => exact .letInstr derivation fresh take tail
  | function intro distinct returnFresh selfFresh captures callee =>
    exact .letFunctionInstr intro distinct returnFresh selfFresh captures callee fresh take tail

/-- Framed local contracts are the vector instance of nonrecursive binding. -/
theorem Body.letContWithFrame {ret returnL returnTy external current entryL localCont n scope T label cont next}
    (params : Vector String n) (slots : Vector Slot n) (frame : Context)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (frameBound : ∀ entry ∈ frame, PathBound scope entry.1)
    (continuation : Body ret returnL (params.toList ++ scope) (frame ++ argumentContext params slots)
      cont localCont entryL returnTy external)
    (tail : Body ret returnL (label :: scope) T next (LocalTarget.framed label entryL slots frame :: localCont)
      current returnTy external) :
    Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
      localCont current returnTy external :=
  .letContWithContract params (.framed slots frame) labelFresh distinct paramFresh
    (fun _ mem => let ⟨entry, found, path⟩ := List.mem_map.mp mem; path ▸ frameBound entry found) continuation tail

/-- Nonrecursive binding with only ordered argument slots. -/
theorem Body.letCont {ret returnL returnTy external current entryL localCont n scope T label cont next}
    (params : Vector String n) (slots : Vector Slot n)
    (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
    (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
    (continuation : Body ret returnL (params.toList ++ scope) (argumentContext params slots)
      cont localCont entryL returnTy external)
    (tail : Body ret returnL (label :: scope) T next (LocalTarget.framed label entryL slots :: localCont)
      current returnTy external) :
    Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
      localCont current returnTy external :=
  .letContWithFrame params slots [] labelFresh distinct paramFresh (by simp) continuation tail

/-- Ordered argument slots are the framed instance of recursive binding. -/
theorem Body.letContRec {ret returnL returnTy external current entryL localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret returnL (label :: (params.toList ++ scope)) (argumentContext params slots)
        cont (LocalTarget.framed label entryL slots :: localCont) entryL returnTy external)
      (tail : Body ret returnL (label :: scope) T next (LocalTarget.framed label entryL slots :: localCont) current returnTy external) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont current returnTy external :=
  .letContRecWithContract params (.framed slots []) labelFresh distinct paramFresh
    (by simp [LocalContract.captures]) continuation tail

/-- The legacy unary result slot is the singleton template instance. -/
theorem Body.call {ret returnL returnTy external current localCont n scope T rest fn label resultName slot frame}
      (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector Expr n)
      (fnBound : PathBound scope fn) (bound : ∀ p ∈ args.toList, PathBound scope p)
      (targetBound : label ∈ scope) (unshadowed : label ≠ "_r") (resultFresh : resultName ∉ scope)
      (known : (fn, .function scheme) ∈ T)
      (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
      (borrowsLive : CallBorrowLifetimes current external (scheme.instantiate selected).borrowLifetimes)
      (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
      (take : ExtractInputs T (pathArgumentContext args (scheme.instantiate selected).slots) rest)
      (target : CallTarget ret returnL returnTy localCont label current (.single slot frame))
      (result : ContextIncl current external
        ((.var resultName, .whole (scheme.instantiate selected).result.contents) :: rest)
        (frame ++ [(.var resultName, slot)])) :
      Body ret returnL scope T (Typing.callTo fn args.toList (.var label)) localCont current returnTy external :=
  .callTemplate scheme selected args fnBound bound targetBound unshadowed resultFresh known live borrowsLive
    declared take target (by rw [ContextTemplate.plug_single]; exact result)

/-- The existing operation-specific rules elaborate to the generic core let or sequence. -/
theorem Body.new {ret returnL returnTy external current localCont scope T x n next} (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .whole (.uninit n)) :: T) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (newExpr (n : Int)) next) localCont current returnTy external :=
  .letInstr (.new n) fresh .nil tail

theorem Body.intLiteral {ret returnL returnTy external current localCont scope T x next} (z : Int)
      (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .value .integer) :: T)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.lit (.int z)) next) localCont current returnTy external :=
  .letInstr (.intLiteral z) fresh .nil tail

theorem Body.boolLiteral {ret returnL returnTy external current localCont scope T x next} (b : Bool)
      (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .value .boolean) :: T)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (Typing.boolLiteral b).toExpr next) localCont current returnTy external :=
  .letInstr (.boolLiteral b) fresh .nil tail

theorem Body.intOp {ret returnL returnTy external current localCont scope T rest x p q next}
      (op : IntOp) (fresh : x ∉ scope) (left : PathBound scope p) (right : PathBound scope q)
      (take : ExtractInputs T [(p, .value .integer), (q, .value .integer)] rest)
      (tail : Body ret returnL (x :: scope) ((.var x, .value (intOpLayout op)) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.binOp op.binOp p q) next)
        localCont current returnTy external :=
  .letInstr (.intOp op left right) fresh take tail

theorem Body.delete {ret returnL returnTy external current localCont scope T rest p ty next} (bound : p ∈ scope)
      (take : Extract (.var p) (.whole ty) T rest) (tail : Body ret returnL scope rest next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (deleteExpr (ty.width : Int) (.var p)) next) localCont current returnTy external :=
  .seqInstr (.delete ty (.var bound)) (.cons take .nil) tail

theorem Body.sumUnit {ret returnL returnTy external current localCont scope T rest p variants next} {tag : Nat} (bound : p ∈ scope)
      (lookup : variants[tag]? = some .unit)
      (take : T.Perm ((.var p, .whole (.uninit (Layout.sum variants).width)) :: rest))
      (tail : Body ret returnL scope ((.var p, .whole (.initialized (.sum variants))) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumUnitExpr (tag : Int) (.var p)) next) localCont current returnTy external :=
  .seqInstr (.sumUnit (.var bound) lookup (.whole (.uninit (Layout.sum variants).width) _ rfl)) (.cons (.perm take) .nil) tail

theorem Body.sumUnitSlice {ret returnL returnTy external current localCont scope T rest p n variants next} {tag : Nat}
      (bound : PathBound scope p) (lookup : variants[tag]? = some .unit)
      (take : Extract p (.slice n (.uninit (Layout.sum variants).width)) T rest)
      (tail : Body ret returnL scope ((p, .slice n (.initialized (.sum variants))) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumUnitExpr (tag : Int) p) next)
        localCont current returnTy external :=
  .seqInstr (.sumUnit bound lookup (.slice n (.uninit (Layout.sum variants).width) _ rfl)) (.cons take .nil) tail

theorem Body.sumMove {ret returnL returnTy external current localCont scope T rest dst src payload variants next} {tag : Nat}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (lookup : variants[tag]? = some payload)
      (take : T.Perm ((.var dst, .whole (.uninit (Layout.sum variants).width)) ::
        (.var src, .whole (.initialized payload)) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole (.initialized (.sum variants))) ::
        (.var src, .whole (.uninit payload.width)) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (sumMemcpyExpr (tag : Int) (payload.width : Int)
        (.var dst) (.var src)) next) localCont current returnTy external :=
  .seqInstr (.sumMemcpy (.var dstBound) (.var srcBound) lookup
    (.whole (.uninit (Layout.sum variants).width) _ rfl) (.moveWhole (.initialized payload)))
    (.cons (.perm take) (.cons (.perm (.refl _)) .nil)) tail

theorem Body.memcpy {ret returnL returnTy external current localCont scope T rest dst src
      dstIn dstOut srcIn srcOut ty next}
      (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess current external dstIn ty dstOut) (read : ReadAccess current external srcIn ty srcOut)
      (take : ExtractInputs T [(dst, dstIn), (src, srcIn)] rest)
      (tail : Body ret returnL scope ((dst, dstOut) :: (src, srcOut) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (memcpyExpr dst (.lit (.int ty.width)) src) next)
        localCont current returnTy external :=
  .seqInstr (.memcpy dstBound srcBound write read) take tail

theorem Body.assign {ret returnL returnTy external current localCont scope T rest dst src dstIn dstOut slot ty next}
      (value : Boxable slot ty) (dstBound : PathBound scope dst) (srcBound : PathBound scope src)
      (write : WriteAccess current external dstIn ty dstOut)
      (take : ExtractInputs T [(dst, dstIn), (src, slot)] rest)
      (tail : Body ret returnL scope ((dst, dstOut) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (.write .na1 dst src) next) localCont current returnTy external :=
  .seqInstr (.assign value dstBound srcBound write) take tail

theorem Body.deref {ret returnL returnTy external current localCont scope T rest p x slot ty srcIn srcOut next}
      (value : Boxable slot ty) (fresh : x ∉ scope) (bound : PathBound scope p)
      (read : ReadAccess current external srcIn ty srcOut) (take : Extract p srcIn T rest)
      (tail : Body ret returnL (x :: scope) ((.var x, slot) :: (p, srcOut) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.read .na1 p) next) localCont current returnTy external :=
  .letInstr (.deref value bound read) fresh (.cons take .nil)
    (.permute (.swap _ _ _) tail)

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
  | layout _ width | typed _ width => exact width
  | typedWhole ty => exact core_contents_width (.owned ty.width ty)
  | unique | ownedWhole | ownedSlice | callback | recursiveCallable => rfl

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
    (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
    (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
    (tail : Body ret returnL (out :: scope) ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
      next localCont current returnTy external) :
    Body ret returnL scope T (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out) next)
      localCont current returnTy external :=
  .letCallWithInclusion scheme selected args fresh labelFresh distinct fnBound bound known live
    (call_borrows_from_membership borrowsLive) declared take tail

/-! A named source constructor for the common post-return cleanup shape.
The continuation remains an inductive `Body` derivation. Its input contains
the actual result slot, so the caller must derive the cleanup from that slot
before the outer continuation can consume the residual frame. -/
theorem Body.letCallDelete {ret returnL returnTy external current localCont n scope T rest fn out next}
    (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
    (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
    (bound : ∀ p ∈ args.toList, p ∈ scope)
    (known : (.var fn, .function scheme) ∈ T)
    (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
    (borrowsLive : (scheme.instantiate selected).borrowLifetimes ⊆ current.map Prod.fst)
    (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
    (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
    (cleanup : Body ret returnL (out :: scope)
      ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
      (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next)
      localCont current returnTy external) :
    Body ret returnL scope T
      (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out)
        (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next))
      localCont current returnTy external :=
  Body.letCall scheme selected args fresh labelFresh distinct fnBound bound known live borrowsLive
    declared take cleanup

/-- A closed main is derivable at each call lifetime supplied by the frozen function type. -/
abbrev MainDerivation (ret : String) (e : Expr) : Prop :=
  ∀ κ : Lft, Body ret [(κ, [])] [ret] [] e

/-- A named source import and its exact slot. The implementation is supplied
during linking. -/
structure ImportDecl where
  name : String
  slot : Slot

def importContext (imports : List ImportDecl) : Context :=
  imports.map fun decl => (.var decl.name, decl.slot)

/-- A nullary source main with named imports and the frozen return contract. -/
structure OpenMainDerivation (imports : List ImportDecl) (ret : String) (e : Expr) : Prop where
  distinct : (ret :: imports.map ImportDecl.name).Nodup
  hasty : ∀ decl ∈ imports, decl.slot.isHasty
  body : ∀ κ : Lft, Body ret [(κ, [])] (ret :: imports.map ImportDecl.name) (importContext imports) e

abbrev Environment := List (String × Value)

def Environment.names (env : Environment) : List String := env.map Prod.fst

def importEnvironment (bindings : List (ImportDecl × Value)) : Environment :=
  bindings.map fun (decl, value) => (decl.name, value)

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

mutual
  /-- Interpret every finite type through the same packed ownership and sharing laws. -/
  noncomputable def CoreType.interp : CoreType → PackedType GF
    | .layout ty => ty.interp
    | .owned n ty => Shared.OwnedPointer.packedOwnPtr n ty.interp
    | .unique κ ty => Shared.UniqueRef.packedUniqueRef κ ty.interp
    | .shared κ ty => sharedRef κ ty.interp
    | .product fields => packedProduct (CoreType.interpList fields)
    | .sum variants => packedSum (CoreType.interpList variants)
    | .recursive body guarded => body.fixed guarded

  noncomputable def CoreType.interpList : List CoreType → List (PackedType GF)
    | [] => []
    | ty :: rest => ty.interp :: CoreType.interpList rest
end

mutual
  noncomputable def CallbackScheme.interp : CallbackScheme → PackedType GF
    | .fixed args result edges => packedFunction (fun _ : Unit =>
        ⟨(Signature.mk args.toVector result edges).external, args.interp id, result.interpAt id⟩)
    | .forLifetimes args result edges => packedFunction (fun selected =>
        let scheme := SignatureScheme.forLifetimes (Signature.mk args.toVector result edges)
        let resolve := LifetimeRef.resolve selected
        ⟨(scheme.instantiate selected).external, args.interp resolve, result.interpAt resolve⟩)

  noncomputable def SignatureArgument.interpAt {binder : SignatureBinder} (resolve : binder.Ref → Lft) :
      SignatureArgument binder → PackedType GF
    | .owned ty => ty.interp
    | .unique κ ty => Shared.UniqueRef.packedUniqueRef (resolve κ) ty.interp
    | .callback scheme => scheme.interp
    | .core ty => (ty.mapLifetime resolve).toCore.interp
    | .scopedPayload payload => payload.interp

  noncomputable def SignatureArguments.interp {binder : SignatureBinder} (resolve : binder.Ref → Lft) {n : Nat} :
      SignatureArguments binder n → Vector (PackedType GF) n
    | .nil => #v[]
    | .push args arg => (args.interp resolve).push (arg.interpAt resolve)
end

noncomputable def SignatureArgument.interp : FunctionArgument → PackedType GF
  | .core ty => ty.toCore.interp
  | arg => arg.interpAt id

noncomputable def Signature.interp {n : Nat} (signature : FunctionSignature n) : FunctionParams GF n :=
  ⟨signature.external, signature.args.map SignatureArgument.interp, signature.result.interp⟩

noncomputable def SignatureScheme.interp {n : Nat} (scheme : FunctionScheme n)
    (x : SignatureScheme.Parameter scheme) : FunctionParams GF n :=
  Signature.interp (SignatureScheme.instantiate scheme x)

noncomputable def NestedPointer.interp (pointer : NestedPointer) : PackedType GF :=
  pointer.type.interp

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own
  | .typed ty => ty.interp.own
  | .ownedPointer n ty => Borrow.ownPtrOwnership n ty.width ty.interp.own
  | .unique κ ty => uniqOwnership κ ty.interp.own
  | .callback scheme => (CallbackScheme.interp (GF := GF) scheme).own
  | .scopedPayload payload => (payload.interp (GF := GF)).own

noncomputable def Slot.own : Slot → Ownership GF
  | .whole ty => boxOwnership ty.width ty.own
  | .slice n ty => Borrow.ownPtrOwnership n ty.width ty.own
  | .value ty => ty.interp.own
  | .typed ty => ty.interp.own
  | .unique κ ty | .blockedUnique _ κ ty => uniqOwnership κ ty.interp.own
  | .shared κ ty | .blockedShared κ ty => (sharedRef κ ty.interp).own
  | .blockedBox _ ty => boxOwnership ty.width ty.interp.own
  | .uniqueNested κ pointer => uniqOwnership κ pointer.contents.own
  | .sharedNested κ pointer => (sharedRef κ pointer.interp).own
  | .blockedNestedBox _ pointer => boxOwnership pointer.contents.width pointer.contents.own
  | .function scheme => functionOwnership scheme.interp

noncomputable def Slot.entry (slot : Slot) (p : Expr) : TypeCtxEntry GF :=
  match slot with
  | .blockedBox κ _ | .blockedUnique κ _ _ | .blockedShared κ _ | .blockedNestedBox κ _ => .blocked p κ slot.own
  | _ => .hasty p slot.own

/-- Separate semantic obligations of a link. In each functor bundle,
each supplied value must own the exact interpretation of its source slot. -/
def TypedImports (bindings : List (ImportDecl × Value)) : Prop :=
  ∀ binding ∈ bindings, TypedVal binding.2 (binding.1.slot.own (GF := GF))

noncomputable def Context.interp (env : Environment) (T : Context) : TypeCtx GF :=
  T.map fun (p, slot) => slot.entry (env.close p)

/-- Interpret retained entries at their original paths and the produced
entry at the actual returned value. -/
noncomputable def InstructionOutput.interp (env : Environment) (output : InstructionOutput)
    (v : Value) : TypeCtx GF :=
  Context.interp env output.retained ++ output.result.toList.map (fun slot => slot.entry v.toExpr)

/-- The interpreted linear input, in the frozen order of the argument vector. -/
noncomputable def ownedInputs {n : Nat} (slots : Vector Slot n) (args : Vector Value n) : TypeCtx GF :=
  (args.zipWith (fun v slot => slot.entry v.toExpr) slots).toList

/-- The semantic contract of a named local continuation. -/
noncomputable def ownedEntry {n : Nat} (L : LocalCtx) (slots : Vector Slot n) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, n, ownedInputs slots⟩

/-- Close captured paths, and plug the already closed argument values. -/
noncomputable def ContextTemplate.interp {n : Nat} (template : ContextTemplate n)
    (env : Environment) (args : Vector Value n) : TypeCtx GF :=
  template.map fun (path, slot) => slot.entry (path.instantiate env.close (args.map Value.toExpr))

noncomputable def LocalContract.interp {n : Nat} (contract : LocalContract n)
    (env : Environment) (args : Vector Value n) : TypeCtx GF :=
  match contract with
  | .framed slots frame => Context.interp env frame ++ ownedInputs slots args
  | .template input => input.interp env args

/-- Boolean values select an ordered resource template. Other values
demand Boolean ownership at that value, an unsatisfiable input context. -/
noncomputable def TargetContract.interp {n : Nat} (contract : TargetContract n)
    (env : Environment) (args : Vector Value n) : TypeCtx GF :=
  match contract with
  | .fixed contract => contract.interp env args
  | .selectBool position branches =>
    match decodeBool args[position.val] with
    | some b => (branches b).interp env args
    | none => [.hasty args[position.val].toExpr boolOwnership]

/-- Frozen continuation membership records an input context function on
the exact argument vector. -/
noncomputable def targetEntry (env : Environment) (target : LocalTarget) (k : Value) : ContCtxEntry GF :=
  ⟨k, target.entryL, target.arity, target.contract.interp env⟩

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
      (resolved : env.close (.var target.name) = k.toExpr)
      (capturesBound : ∀ path ∈ target.contract.captures, PathBound env.names path)
      (tail : ContinuationsInterp returnL ret env K C returnTy) :
      ContinuationsInterp returnL ret env (target :: K) (targetEntry env target k :: C) returnTy

end Interpretation

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
