module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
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
[blocked context extraction](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L250-275),
[unblocking](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-311),
[owned case](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L11-55),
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

/-- Unit has zero width. Products lay out their fields adjacently, and
sums reserve a tag and space for the largest variant. -/
inductive Layout where
  | unit
  | sum (variants : List Layout)
  | product (fields : List Layout)

mutual
  def Layout.width : Layout → Nat
    | .unit => 0
    | .sum variants => 1 + maxWidth variants
    | .product fields => totalWidth fields

  def maxWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => max ty.width (maxWidth rest)

  def totalWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => ty.width + totalWidth rest
end

/-- The pointee of an owning context entry. A boxed unique view occupies one cell. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)
  | unique (lifetime : Lft) (pointee : Layout)

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width
  | .unique .. => 1

/-- Frozen function inputs and continuation results are boxed. The borrowed
form contains a unique reference to a lifetime-free pointee layout. -/
inductive FunctionArgument (α : Type := Lft) where
  | owned (layout : Layout)
  | unique (lifetime : α) (pointee : Layout)

def FunctionArgument.contents : FunctionArgument → Contents
  | .owned ty => .initialized ty
  | .unique κ ty => .unique κ ty

def FunctionArgument.mapLifetime {α β : Type} (f : α → β) : FunctionArgument α → FunctionArgument β
  | .owned ty => .owned ty
  | .unique κ ty => .unique (f κ) ty

def FunctionArgument.lifetime {α : Type} : FunctionArgument α → Option α
  | .owned _ => none
  | .unique κ _ => some κ

/-- First-order boxed inputs in order and one boxed result. Borrow lifetimes
are fixed by this signature before the function's fresh call lifetime is bound. -/
structure FunctionSignature (n : Nat) (α : Type := Lft) where
  args : Vector (FunctionArgument α) n
  result : FunctionArgument α

def FunctionSignature.borrowLifetimes {n : Nat} {α : Type} (signature : FunctionSignature n α) : List α :=
  signature.args.toList.filterMap FunctionArgument.lifetime ++ signature.result.lifetime.toList

theorem FunctionSignature.result_lifetime_mem {n : Nat} {signature : FunctionSignature n}
    {L : LocalCtx} {κ : Lft} {ty : Layout} (result : signature.result = .unique κ ty)
    (borrowsLive : signature.borrowLifetimes ⊆ L.map Prod.fst) : κ ∈ L.map Prod.fst := by
  apply borrowsLive
  simp [FunctionSignature.borrowLifetimes, result, FunctionArgument.lifetime]

/-- An internally generated call lifetime absent from the caller's locals
cannot supply the borrowed result slot of `Body.letCall`. -/
theorem FunctionSignature.call_local_result_rejected {n : Nat} {signature : FunctionSignature n}
    {L : LocalCtx} {call : Lft} {ty : Layout} (fresh : call ∉ L.map Prod.fst)
    (result : signature.result = .unique call ty) :
    ¬ signature.borrowLifetimes ⊆ L.map Prod.fst :=
  fun borrowsLive => fresh (signature.result_lifetime_mem result borrowsLive)

/-- The [`FP_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L13-16)
constraints for the supported types. Each [unique input or result](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L45-46)
contributes an edge from the fresh call lifetime. -/
def FunctionSignature.external {n : Nat} (signature : FunctionSignature n) (call : Lft) : ExternalCtx :=
  signature.borrowLifetimes.map fun κ => (call, κ)

/-- A lifetime in a signature is fixed or names one of its bound indices. -/
inductive LifetimeRef (m : Nat) where
  | fixed (lifetime : Lft)
  | bound (index : Fin m)

def LifetimeRef.resolve {m : Nat} (selected : Vector Lft m) : LifetimeRef m → Lft
  | .fixed κ => κ
  | .bound i => selected[i]

/-- A first-order signature with fixed lifetimes or an indexed external
lifetime binder. Unique positions may repeat an index and mix with fixed lifetimes. -/
inductive FunctionScheme (n : Nat) where
  | fixed (signature : FunctionSignature n)
  | forLifetimes {m : Nat} (signature : FunctionSignature n (LifetimeRef m))

def FunctionScheme.Parameter {n : Nat} : FunctionScheme n → Type
  | .fixed _ => Unit
  | .forLifetimes (m := m) _ => Vector Lft m

/-- Instantiate from the explicitly selected vector before introducing the
fresh call lifetime. The caller's local context is used for membership. -/
def FunctionScheme.instantiate {n : Nat} (scheme : FunctionScheme n) :
    scheme.Parameter → FunctionSignature n :=
  match scheme with
  | .fixed signature => fun _ => signature
  | .forLifetimes signature => fun selected =>
    ⟨signature.args.map (FunctionArgument.mapLifetime (LifetimeRef.resolve selected)),
      signature.result.mapLifetime (LifetimeRef.resolve selected)⟩

/-- Owning paths, borrowing views, blocked owners, and known functions. -/
inductive Slot where
  | whole (contents : Contents)
  | slice (allocation : Nat) (contents : Contents)
  | unique (lifetime : Lft) (layout : Layout)
  | blockedBox (lifetime : Lft) (layout : Layout)
  | function {n : Nat} (scheme : FunctionScheme n)

/-- The layout of a slot. Only owning slots supply pointer freeability. -/
def Slot.contents : Slot → Contents
  | .whole ty | .slice _ ty => ty
  | .unique _ ty | .blockedBox _ ty => .initialized ty
  | .function _ => .uninit 1

def Slot.allocation : Slot → Nat
  | .whole ty => ty.width
  | .slice n _ => n
  | .unique _ ty | .blockedBox _ ty => ty.width
  | .function _ => 1

/-- A blocked owner is unavailable to hasty extraction until its lifetime ends. -/
def Slot.isHasty : Slot → Bool
  | .blockedBox .. => false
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
  | slot => slot

/-- Recover matching blocked owners in place. All other entries keep their paths and slots. -/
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

def FunctionSignature.slots {n : Nat} (signature : FunctionSignature n) : Vector Slot n :=
  signature.args.map (fun arg => .whole arg.contents)

/-- A finite liveness witness follows declared local parents and external
inclusion edges. An external edge lends from its left lifetime to its right. -/
inductive CallLifetime (L : LocalCtx) : Lft → (external : ExternalCtx := []) → Prop where
  | fromParents {κ parents external} : (κ, parents) ∈ L →
      (∀ parent ∈ parents, CallLifetime L parent external) → CallLifetime L κ external
  | fromExternal {κ target external} : (κ, target) ∈ external →
      CallLifetime L κ external → CallLifetime L target external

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
  /-- Frozen memcpy using read_own_move and write_own on whole boxes. -/
  | move {ret returnL returnTy external current localCont scope T rest dst src ty next}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (take : T.Perm ((.var dst, .whole (.uninit ty.width)) :: (.var src, .whole ty) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole ty) :: (.var src, .whole (.uninit ty.width)) :: rest) next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (memcpyExpr (.var dst) (.lit (.int ty.width)) (.var src)) next) localCont current returnTy external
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

  /-- Move a unique value into an uninitialized one-cell argument box. -/
  | packUnique {ret returnL returnTy external current localCont scope T rest dst src κ ty next}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (take : T.Perm ((.var dst, .whole (.uninit 1)) :: (.var src, .unique κ ty) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole (.unique κ ty)) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn .anon (.write .na1 (.var dst) (.var src)) next)
        localCont current returnTy external

  /-- Move a unique value out of the argument box. The now-uninitialized
  allocation retains its freeability. -/
  | unpackUnique {ret returnL returnTy external current localCont scope T rest p x κ ty next}
      (fresh : x ∉ scope) (bound : p ∈ scope)
      (take : Extract (.var p) (.whole (.unique κ ty)) T rest)
      (tail : Body ret returnL (x :: scope)
        ((.var x, .unique κ ty) :: (.var p, .whole (.uninit 1)) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (.letIn (.named x) (.read .na1 (.var p)) next)
        localCont current returnTy external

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

  /-- Frozen letcall installs a unary result continuation and calls the known
  callee. It receives the exact boxed result and residual context after the
  fresh call lifetime ends. Every borrow in the signature is a caller local. -/
  | letCall {ret returnL returnTy external current localCont n scope T rest fn out next}
      (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
      (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (known : (.var fn, .function scheme) ∈ T)
      (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
      (borrowsLive : (scheme.instantiate selected).borrowLifetimes ⊆ current.map Prod.fst)
      (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
      (tail : Body ret returnL (out :: scope) ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
        next localCont current returnTy external) :
      Body ret returnL scope T (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out) next)
        localCont current returnTy external

  /-- Frozen weakening for a persistent function value. -/
  | forgetFunction {ret returnL returnTy external current localCont n scope T rest p e}
      {scheme : FunctionScheme n} (take : Extract p (.function scheme) T rest)
      (tail : Body ret returnL scope rest e localCont current returnTy external) :
      Body ret returnL scope T e localCont current returnTy external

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
    | .sum variants => packedSum (interpVariants variants)
    | .product fields => packedProduct (interpVariants fields)

  noncomputable def interpVariants : List Layout → List (PackedType GF)
    | [] => []
    | ty :: rest => ty.interp :: interpVariants rest
end

noncomputable def FunctionArgument.interp : FunctionArgument → PackedType GF
  | .owned ty => ty.interp
  | .unique κ ty => Shared.UniqueRef.packedUniqueRef κ ty.interp

noncomputable def FunctionSignature.interp {n : Nat} (signature : FunctionSignature n) : FunctionParams GF n :=
  ⟨signature.external, signature.args.map FunctionArgument.interp, signature.result.interp⟩

noncomputable def FunctionScheme.interp {n : Nat} (scheme : FunctionScheme n)
    (x : scheme.Parameter) : FunctionParams GF n :=
  (scheme.instantiate x).interp

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own
  | .unique κ ty => uniqOwnership κ ty.interp.own

noncomputable def Slot.own : Slot → Ownership GF
  | .whole ty => boxOwnership ty.width ty.own
  | .slice n ty => Borrow.ownPtrOwnership n ty.width ty.own
  | .unique κ ty => uniqOwnership κ ty.interp.own
  | .blockedBox _ ty => boxOwnership ty.width ty.interp.own
  | .function scheme => functionOwnership scheme.interp

noncomputable def Slot.entry (slot : Slot) (p : Expr) : TypeCtxEntry GF :=
  match slot with
  | .blockedBox κ _ => .blocked p κ slot.own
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
