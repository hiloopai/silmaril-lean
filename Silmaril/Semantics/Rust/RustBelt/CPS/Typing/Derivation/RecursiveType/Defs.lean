module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

/-- The body of a single source `μ` binder. The only free type variable
is `self`. Products and sums do not guard it. -/
inductive RecursiveBody (α : Type := Lft) where
  | self
  | unit
  | integer
  | boolean
  | owned (allocation : Nat) (pointee : RecursiveBody α)
  | unique (lifetime : α) (pointee : RecursiveBody α)
  | shared (lifetime : α) (pointee : RecursiveBody α)
  | product (fields : List (RecursiveBody α))
  | sum (variants : List (RecursiveBody α))

namespace RecursiveBody

mutual
  /-- Substitute the lifetime vocabulary in an open data body. The type
  variable remains bound by the enclosing fixpoint. -/
  def mapLifetime {α β : Type} (f : α → β) : RecursiveBody α → RecursiveBody β
    | .self => .self
    | .unit => .unit
    | .integer => .integer
    | .boolean => .boolean
    | .owned n body => .owned n (body.mapLifetime f)
    | .unique κ body => .unique (f κ) (body.mapLifetime f)
    | .shared κ body => .shared (f κ) (body.mapLifetime f)
    | .product fields => .product (mapLifetimes f fields)
    | .sum variants => .sum (mapLifetimes f variants)

  def mapLifetimes {α β : Type} (f : α → β) : List (RecursiveBody α) → List (RecursiveBody β)
    | [] => []
    | body :: rest => body.mapLifetime f :: mapLifetimes f rest
end

mutual
  /-- Source guardedness. Every occurrence of the bound variable is
  below an owning pointer or a reference. -/
  inductive Guarded {α : Type} : RecursiveBody α → Prop where
    | unit : Guarded .unit
    | integer : Guarded .integer
    | boolean : Guarded .boolean
    | owned (n : Nat) (body : RecursiveBody α) : Guarded (.owned n body)
    | unique (κ : α) (body : RecursiveBody α) : Guarded (.unique κ body)
    | shared (κ : α) (body : RecursiveBody α) : Guarded (.shared κ body)
    | product {fields} : GuardedList fields → Guarded (.product fields)
    | sum {variants} : GuardedList variants → Guarded (.sum variants)

  inductive GuardedList {α : Type} : List (RecursiveBody α) → Prop where
    | nil : GuardedList []
    | cons {ty types} : Guarded ty → GuardedList types → GuardedList (ty :: types)
end

theorem Guarded.self_rejected {α : Type} : ¬ Guarded (.self : RecursiveBody α) :=
  fun guard => nomatch guard

mutual
  def width {α : Type} (selfWidth : Nat) : RecursiveBody α → Nat
    | .self => selfWidth
    | .unit => 0
    | .integer | .boolean | .owned .. | .unique .. | .shared .. => 1
    | .product fields => (widths selfWidth fields).sum
    | .sum variants => 1 + (widths selfWidth variants).foldr max 0

  def widths {α : Type} (selfWidth : Nat) : List (RecursiveBody α) → List Nat
    | [] => []
    | ty :: types => width selfWidth ty :: widths selfWidth types
end

/-- Ordered lifetime metadata. The same calculation works on scoped
lifetime atoms and on interpreted lifetimes. -/
structure Requirements (α : Type := Lft) where
  lifetimes : List α
  external : List (α × α)

def Requirements.map {α β : Type} (f : α → β) (req : Requirements α) : Requirements β :=
  ⟨req.lifetimes.map f, req.external.map (fun (κ, parent) => (f κ, f parent))⟩

mutual
  def requirements {α : Type} (self : Requirements α) : RecursiveBody α → Requirements α
    | .self => self
    | .unit | .integer | .boolean => ⟨[], []⟩
    | .owned _ ty => requirements self ty
    | .unique κ ty | .shared κ ty =>
      let inside := requirements self ty
      ⟨[κ], inside.external ++ inside.lifetimes.map (fun α => (κ, α))⟩
    | .product types | .sum types => requirementsList self types

  def requirementsList {α : Type} (self : Requirements α) : List (RecursiveBody α) → Requirements α
    | [] => ⟨[], []⟩
    | ty :: types =>
      let first := requirements self ty
      let rest := requirementsList self types
      ⟨first.lifetimes ++ rest.lifetimes, first.external ++ rest.external⟩
end

/-- Frozen [`type_fixpoint_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L20-37).
Pass one interprets self with empty lifetime and edge lists. Pass two
uses the discovered lifetime list for self, with its edge list still empty. -/
def fixedRequirements {α : Type} (body : RecursiveBody α) : Requirements α :=
  let lifetimes := (body.requirements ⟨[], []⟩).lifetimes
  ⟨lifetimes, (body.requirements ⟨lifetimes, []⟩).external⟩

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def interp (self : PackedType GF) : RecursiveBody → PackedType GF
    | .self => self
    | .unit => packedUnit
    | .integer => intPacked
    | .boolean => boolPacked
    | .owned n ty => Shared.OwnedPointer.packedOwnPtr n (interp self ty)
    | .unique κ ty => Shared.UniqueRef.packedUniqueRef κ (interp self ty)
    | .shared κ ty => sharedRef κ (interp self ty)
    | .product fields => packedProduct (interpList self fields)
    | .sum variants => packedSum (interpList self variants)

  noncomputable def interpList (self : PackedType GF) : List RecursiveBody → List (PackedType GF)
    | [] => []
    | ty :: types => interp self ty :: interpList self types
end

def interpWf (body : RecursiveBody) (self : PackedType GF) (wf : TyWf self) : TyWf (body.interp self) :=
  let required := body.requirements ⟨wf.lfts, wf.wfE⟩
  ⟨required.lifetimes, required.external⟩

end RecursiveBody

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
