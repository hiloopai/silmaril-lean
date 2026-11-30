module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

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

/-- The two forms of pointee in an owned context entry. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width

/-- Owning paths, borrowing views, and the blocked original whole allocation. -/
inductive Slot where
  | whole (contents : Contents)
  | slice (allocation : Nat) (contents : Contents)
  | unique (lifetime : Lft) (layout : Layout)
  | blockedBox (lifetime : Lft) (layout : Layout)

def Slot.contents : Slot → Contents
  | .whole ty | .slice _ ty => ty
  | .unique _ ty | .blockedBox _ ty => .initialized ty

def Slot.allocation : Slot → Nat
  | .whole ty => ty.width
  | .slice n _ => n
  | .unique _ ty | .blockedBox _ ty => ty.width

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

/-- Consume a context in continuation argument order. Move blocked entries
intact and use ordinary extraction for hasty entries. The remainder is empty. -/
inductive ExtractInputs : Context → Context → Prop where
  | nil : ExtractInputs [] []
  | cons {p slot T rest inputs} :
      Extract p slot T rest → ExtractInputs rest inputs → ExtractInputs T ((p, slot) :: inputs)
  | blocked {p κ ty T rest inputs} :
      T.Perm ((p, .blockedBox κ ty) :: rest) → ExtractInputs rest inputs →
      ExtractInputs T ((p, .blockedBox κ ty) :: inputs)

/-- Every argument supplies the owned slot at the same vector index. -/
def argumentContext {n : Nat} (names : Vector String n) (slots : Vector Slot n) : Context :=
  (names.zipWith (fun name slot => (Expr.var name, slot)) slots).toList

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
continuation expecting a boxed unit and a lexical list of local targets.
Local targets have arbitrary arities and an explicit entry lifetime context.
The return contract is fixed throughout a derivation. Binders are fresh and named. -/
inductive Body (ret : String) (returnL : LocalCtx) :
    List String → Context → Expr → (localCont : LocalTargets := []) →
    (current : LocalCtx := returnL) → Prop where
  /-- Frozen allocation and let. The new box has uninitialized contents. -/
  | new {current localCont scope T x n next} (fresh : x ∉ scope)
      (tail : Body ret returnL (x :: scope) ((.var x, .whole (.uninit n)) :: T) next localCont current) :
      Body ret returnL scope T (.letIn (.named x) (newExpr (n : Int)) next) localCont current
  /-- Frozen letpath, consuming exactly the extracted entry and renaming its path. -/
  | letpath {current localCont scope T rest x p slot next} (fresh : x ∉ scope) (bound : PathBound scope p)
      (take : Extract p slot T rest)
      (tail : Body ret returnL (x :: scope) ((.var x, slot) :: rest) next localCont current) :
      Body ret returnL scope T (.letIn (.named x) p next) localCont current
  /-- Frozen deletion of an exactly sized whole box. -/
  | delete {current localCont scope T rest p ty next} (bound : p ∈ scope)
      (take : Extract (.var p) (.whole ty) T rest) (tail : Body ret returnL scope rest next localCont current) :
      Body ret returnL scope T (.letIn .anon (deleteExpr (ty.width : Int) (.var p)) next) localCont current
  /-- Frozen unit injection. Retype the destination while its unwritten tail
  becomes padding. -/
  | sumUnit {current localCont scope T rest p variants next} {tag : Nat} (bound : p ∈ scope)
      (lookup : variants[tag]? = some .unit)
      (take : T.Perm ((.var p, .whole (.uninit (Layout.sum variants).width)) :: rest))
      (tail : Body ret returnL scope ((.var p, .whole (.initialized (.sum variants))) :: rest) next localCont current) :
      Body ret returnL scope T (.letIn .anon (sumUnitExpr (tag : Int) (.var p)) next) localCont current
  /-- Frozen sum payload memcpy with an owning move source. The source
  keeps its allocation and becomes uninitialized. -/
  | sumMove {current localCont scope T rest dst src payload variants next} {tag : Nat}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (lookup : variants[tag]? = some payload)
      (take : T.Perm ((.var dst, .whole (.uninit (Layout.sum variants).width)) ::
        (.var src, .whole (.initialized payload)) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole (.initialized (.sum variants))) ::
        (.var src, .whole (.uninit payload.width)) :: rest) next localCont current) :
      Body ret returnL scope T (.letIn .anon (sumMemcpyExpr (tag : Int) (payload.width : Int)
        (.var dst) (.var src)) next) localCont current
  /-- Frozen memcpy using read_own_move and write_own on whole boxes. -/
  | move {current localCont scope T rest dst src ty next}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (take : T.Perm ((.var dst, .whole (.uninit ty.width)) :: (.var src, .whole ty) :: rest))
      (tail : Body ret returnL scope ((.var dst, .whole ty) :: (.var src, .whole (.uninit ty.width)) :: rest) next localCont current) :
      Body ret returnL scope T (.letIn .anon (memcpyExpr (.var dst) (.lit (.int ty.width)) (.var src)) next) localCont current
  /-- Frozen owned case. The same index selects the layout, expression, and
  choice of branch context. Branches may choose either context independently. -/
  | caseOwn {current localCont scope T rest p owner variants} (arms : List (Expr × CaseMode))
      (bound : PathBound scope p)
      (sum : owner.contents = .initialized (.sum variants))
      (take : Extract p owner T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        Body ret returnL scope (caseContext p owner variants payload rest mode) e localCont current)
      (owning : owner.isOwner := by rfl) :
      Body ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst)) localCont current
  /-- Frozen context borrowing for an initialized whole box at the same path. -/
  | borrowBox {current localCont scope T rest p ty κ e} (bound : PathBound scope p)
      (take : Extract p (.whole (.initialized ty)) T rest)
      (tail : Body ret returnL scope ((p, .unique κ ty) :: (p, .blockedBox κ ty) :: rest)
        e localCont current) : Body ret returnL scope T e localCont current
  /-- Whole-borrow arm of frozen unique case, for a live local with no parents. -/
  | caseUnique {current localCont scope T rest p κ variants} (arms : List Expr)
      (bound : PathBound scope p) (live : (κ, []) ∈ current)
      (take : Extract p (.unique κ (.sum variants)) T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e, variants[i]? = some payload → arms[i]? = some e →
        Body ret returnL scope ((p, .unique κ (.sum variants)) :: rest) e localCont current) :
      Body ret returnL scope T (.case (.read .na1 p) arms) localCont current
  /-- Affine weakening discharges the view; the blocked owner's death wand remains. -/
  | releaseUnique {current localCont scope T rest p κ ty e}
      (take : Extract p (.unique κ ty) T rest)
      (tail : Body ret returnL scope rest e localCont current) :
      Body ret returnL scope T e localCont current
  /-- Rejoin the three slices of a whole allocation as uninitialized cells
  and delete at the original base. The tag requires no type information. -/
  | deleteParts {current localCont scope T rest p variants payload next} (bound : PathBound scope p)
      (variant : payload ∈ variants)
      (take : T.Perm (caseParts p (Layout.sum variants).width variants payload ++ rest))
      (tail : Body ret returnL scope rest next localCont current) :
      Body ret returnL scope T (.letIn .anon (deleteExpr ((Layout.sum variants).width : Int) p) next) localCont current
  /-- The contextual instance of F-consequence for checked product changes. -/
  | productContext {current localCont scope T U e} (changeCtx : ProductContext T U) (tail : Body ret returnL scope U e localCont current) :
      Body ret returnL scope T e localCont current
  /-- The continuation-context component of frozen F-consequence. -/
  | contContext {current localCont required scope T e} (incl : LocalTargets.Incl localCont required)
      (tail : Body ret returnL scope T e required current) : Body ret returnL scope T e localCont current
  /-- Reorder the complete local lifetime context before the body. -/
  | lifetimeContext {current required localCont scope T e} (incl : LocalLifetimeIncl current required)
      (tail : Body ret returnL scope T e localCont required) : Body ret returnL scope T e localCont current
  /-- Begin a lifetime, with the tail derivation uniform in the fresh index. -/
  | newLifetime {current localCont scope T next} (parents : List Lft)
      (tail : ∀ κ : Lft, Body ret returnL scope T next localCont ((κ, parents) :: current)) :
      Body ret returnL scope T (.letIn .anon newLifetimeExpr next) localCont current
  /-- End the head lifetime and restore its matching blocked owners. -/
  | endLifetime {current localCont scope T next κ parents}
      (tail : Body ret returnL scope (unblockContext κ T) next localCont current) :
      Body ret returnL scope T (.letIn .anon endLifetimeExpr next) localCont ((κ, parents) :: current)
  /-- Frozen unary jump consuming the singleton boxed unit input. The
  zero-width uninitialized box is admissible by the frozen unit equivalence. -/
  | jump {localCont scope T p ty} (retBound : ret ∈ scope) (bound : p ∈ scope)
      (unit : ty = .initialized .unit ∨ ty = .uninit 0) (take : T.Perm [(.var p, .whole ty)]) :
      Body ret returnL scope T (.app (.var ret) [.var p]) localCont returnL

  /-- Frozen nonrecursive continuation definition. The continuation can capture
  surrounding values. Its linear context consists solely of the declared
  arguments. The body sees the earlier targets, and the new target is
  scoped to the remainder. -/
  | letCont {current entryL localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret returnL (params.toList ++ scope) (argumentContext params slots) cont localCont entryL)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, slots⟩ :: localCont) current) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont current
  /-- Frozen recursive continuation definition. The body has the declared
  argument resources and can jump to its own contract or an earlier target. -/
  | letContRec {current entryL localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret returnL (label :: (params.toList ++ scope)) (argumentContext params slots)
        cont (⟨label, entryL, n, slots⟩ :: localCont) entryL)
      (tail : Body ret returnL (label :: scope) T next (⟨label, entryL, n, slots⟩ :: localCont) current) :
      Body ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont current
  /-- Frozen jump to a lexical local target, with the full ordered input context. -/
  | jumpLocal {current entryL localCont n scope T label} {slots : Vector Slot n} (args : Vector String n)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (targetBound : label ∈ scope) (target : LocalTargets.Lookup localCont label entryL slots)
      (lifetimes : LocalLifetimeIncl current entryL)
      (take : ExtractInputs T (argumentContext args slots)) :
      Body ret returnL scope T (.app (.var label) (args.toList.map Expr.var)) localCont current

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

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own

noncomputable def Slot.own : Slot → Ownership GF
  | .whole ty => boxOwnership ty.width ty.own
  | .slice n ty => Borrow.ownPtrOwnership n ty.width ty.own
  | .unique κ ty => uniqOwnership κ ty.interp.own
  | .blockedBox _ ty => boxOwnership ty.width ty.interp.own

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
noncomputable def returnEntry (L : LocalCtx) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, 1, fun args => [.hasty (args[0]).toExpr (boxOwnership 0 unitOwnership)]⟩

/-- Interpret each lexical local in order with its resolved value, followed by
the outer return at its fixed lifetime context. -/
inductive ContinuationsInterp (returnL : LocalCtx) (ret : String) (env : Environment) :
    LocalTargets → ContCtx GF → Prop where
  | nil {k : Value} (resolved : env.close (.var ret) = k.toExpr) :
      ContinuationsInterp returnL ret env [] [returnEntry returnL k]
  | cons {target : LocalTarget} {K : LocalTargets} {k : Value} {C : ContCtx GF}
      (resolved : env.close (.var target.name) = k.toExpr) (tail : ContinuationsInterp returnL ret env K C) :
      ContinuationsInterp returnL ret env (target :: K) (ownedEntry target.entryL target.slots k :: C)

end Interpretation

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
