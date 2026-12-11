module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Datatype
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Order

/-! # Ground ordering eliminators and the three published constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order

open Core ToIsabelle.Basic.Order
open scoped Core

abbrev ord := orderingType
abbrev branches : Ty 0 := .arr .bool (.arr .bool (.arr .bool .bool))

/-- Keep the generated definition distinct from the datatype
eliminator, even when their arguments have the same order. -/
inductive Op where
  | both | tag (o : Ordering) | cases | first | last | greater (wrapped : Bool)
  deriving DecidableEq, Repr

def Op.ty : Op → Ty 0
  | .both => .arr .bool (.arr .bool .bool)
  | .tag _ => ord
  | .cases | .first => .arr ord branches
  | .last => .arr .bool (.arr .bool (.arr .bool (.arr ord .bool)))
  | .greater _ => .arr ord (.arr .bool (.arr .bool .bool))

abbrev fragment := Ground.fragment Op.ty
abbrev ref := Ground.ref Op.ty

open Directives.Linker.OrderingTokens (name token)

def kernelName (isa : Bool) : Op → Elaboration.Key
  | .both => Boolean.name isa (.bin .conj)
  | .tag o => if isa then ["Lem_basic_classes", "ordering." ++ name o] else ["ternaryComparisons", token o]
  | .cases => [if isa then "Lem_basic_classes" else "lem_basic_classes", "ordering_cases"]
  | .first => ["ternaryComparisons", "ordering_CASE"]
  | .last => ["Lem_basic_classes", "ordering.case_ordering"]
  | .greater _ => []

def table (isa : Bool) : ImportsTable fragment :=
  let ops : List Op := [.both, .tag .lt, .tag .eq, .tag .gt, .cases, if isa then .last else .first]
  ⟨fun r => kernelName isa (Ground.op r.sym), ops.map ref⟩

def native (isa : Bool) : Directives.Inline.Templates fragment fragment 0
  | ⟨_, .op (.greater _), _⟩ =>
    if isa then .lam (.lam (.lam (lem_app% (.global (ref .last)) [.var 1, .var 1, .var 0, .var 2])))
    else .lam (.lam (.lam (lem_app% (.global (ref .first)) [.var 2, .var 1, .var 1, .var 0])))
  | r => .global r

def model {D : TypeModel} (e : @Val _ D Fin.elim0 ord ≃ carrier.{0}.val) : Model fragment
  | _, .op .both, _ => Bool.and
  | _, .op (.tag o), _ => e.symm (.up o)
  | _, .op .cases, _ | _, .op .first, _ => fun x l m g => caseOrdering l m g (e x)
  | _, .op .last, _ => fun l m g x => caseOrdering l m g (e x)
  | _, .op (.greater _), _ => fun x l g => caseOrdering l l g (e x)

structure Inputs (w : Elaboration.World) where
  old : List TypeCtor
  exported : Standard.Variant.Exported w (schema old)
  ops : @Pattern.Includes w.types _ _ w.runtime exported.layout.model
  ctor : (o : Ordering) → Ctor w (schema old) (0 : Fin 1) (tags.symm o) (name o)

def inputs? {t ss} (d : Linked t ss) : Option (Inputs d.development.world) := do
  let g ← Standard.Variant.exports? d schema
  let ops := Elaboration.includeThrough (datatypeInputs d).includes (Datatype.Adapter.inclusion g.property.layout)
  let get := fun o : Ordering => ctor? d (schema g.val) (0 : Fin 1) (tags.symm o) (name o)
  let l ← get .lt
  let m ← get .eq
  let r ← get .gt
  return ⟨g.val, g.property, ops, fun o => match o with | .lt => l | .eq => m | .gt => r⟩

variable {w : Elaboration.World} (L : Inputs w) {d} {Γ : Ctx 0 d}

def Inputs.view : @Val _ w.types Fin.elim0 ord ≃ carrier.{0}.val :=
  coordinates L.exported.layout Datatype.Adapter.anchor (fun _ => ⟨Bool, false⟩)

def tag (o : Ordering) : Term w.frag Γ ord :=
  .global ⟨_, (L.ctor o).val, fun _ => .bool⟩

def hit (o : Ordering) : Term w.frag Γ (.arr ord .bool) :=
  Datatype.Group.useOp L.ops Datatype.Adapter.anchor (0 : Fin 1) (tags.symm o) (fun _ => .bool) .test

def cond (p x y : Term w.frag Γ .bool) : Term w.frag Γ .bool :=
  lem_app% ((Data.cond .bool).map w.data) [p, x, y]

/-- A constructor row followed by a wildcard has the original first
row as fallback, including when it occurs under a function pattern. -/
def branch (o : Ordering) (x : Term w.frag Γ ord) (y n : Term w.frag Γ .bool) : Term w.frag Γ .bool :=
  cond (cond (.app (hit L o) x) (.bool true) (.bool false)) y (cond (.bool true) n y)

def three (x : Term w.frag Γ ord) (l m g : Term w.frag Γ .bool) : Term w.frag Γ .bool :=
  cond (branch L .lt x (.bool true) (.bool false)) l (cond (branch L .eq x (.bool true) (.bool false)) m g)

def source : Directives.Inline.Templates fragment w.frag 0
  | ⟨_, .op .both, _⟩ => (Boolean.body (.bin .conj)).map w.data
  | ⟨_, .op (.tag o), _⟩ => tag L o
  | ⟨_, .op .cases, _⟩ | ⟨_, .op .first, _⟩ =>
    .lam (.lam (.lam (.lam (three L (.var 3) (.var 2) (.var 1) (.var 0)))))
  | ⟨_, .op .last, _⟩ => .lam (.lam (.lam (.lam (three L (.var 0) (.var 3) (.var 2) (.var 1)))))
  | ⟨_, .op (.greater wrapped), _⟩ => .lam (.lam (.lam (
      let b := branch L .gt (.var 2) (.var 0) (.var 1)
      if wrapped then cond (.bool true) b b else b)))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
