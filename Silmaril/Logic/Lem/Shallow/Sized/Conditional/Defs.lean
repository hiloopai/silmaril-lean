module

public import Silmaril.Logic.Lem.Shallow.Sized.Check
public import Silmaril.Logic.Lem.Numeric.Adapter.Determination
public import Silmaril.Logic.Lem.Numeric.Class.Standard

/-! # Length conditions determined by original, unshadowed applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.Conditional
open Elaboration
open Numeric (Assignment Constraint Satisfies)
variable {w : World} {ns : Namespace} {e : Surface.ExprNode} (m : Matrix ns e)

/-- Only descend through constructors that introduce no bindings.
A direct argument ascription supplies a mandatory type observation. -/
def calls : Nat → Surface.ExprNode → List (Surface.Path × Surface.Ty)
  | 0, _ => []
  | n+1, .app f x =>
    let here := match f.val, x.val with
      | .ident p, .typed _ a => [(p, a)]
      | _, _ => []
    here ++ calls n f.val ++ calls n x.val
  | n+1, .ite c x y => calls n c.val ++ calls n x.val ++ calls n y.val
  | n+1, .typed x _ | n+1, .paren x | n+1, .block x | n+1, .access x .. => calls n x.val
  | _, _ => []

/-- Determine the substitution *before* assuming any range. Phantom
parameters or an observation that fits only some assignments cannot
justify narrowing the domain. -/
structure Demand (w : World) (m : Matrix ns e) where
  path : Surface.Path
  annotation : Surface.Ty
  occurs : ∃ fuel, (path, annotation) ∈ calls fuel m.body.val
  free : path.root.val ∉ m.locals.map Prod.fst
  key : Key
  resolves : ns.Resolves (components path) key
  plain : Numeric.Adapter.Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident path) = false
  available : ns.unavailableAt key = none ∧ w.lookup key = none
  callee : Numeric.Family w.frag
  found : w.familyAt key = some callee
  domain : Numeric.Ty callee.arity callee.lengths
  arrow : ∃ b, callee.scheme.body = .arr domain b
  observed : m.params.Ty
  written : Numeric.Source.TypeIn ns m.params annotation.val observed
  inst : Numeric.Adapter.Determined ⟨[], callee.scheme.body⟩ [] domain observed

variable {m}

def Demand.constraints (a : Demand w m) :=
  a.callee.scheme.ranges.map (·.subst a.inst.sizes)

/-- Admission expressed independently of the instance search. -/
def Demand.Possible (a : Demand w m) (ν : Assignment m.params.sizes.length) : Prop :=
  ∃ μ τ, Satisfies a.callee.scheme.ranges μ ∧ (a.domain.erase μ).subst τ = a.observed.erase ν

def demand? (w : World) (m : Matrix ns e) (fuel : Nat)
    (c : {x // x ∈ calls fuel m.body.val}) : Option (Demand w m) := do
  let p := c.val.1
  let ann := c.val.2
  let ⟨key, h⟩ ← (ns.resolve p.root.span (components p)).toOption
  if free : p.root.val ∉ m.locals.map Prod.fst ∧
      (Numeric.Adapter.Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident p) = false) ∧
      ns.unavailableAt key = none ∧ w.lookup key = none then
    match found : w.familyAt key with
    | none => none
    | some f =>
      match arrow : f.scheme.body with
      | .arr a b => do
        guard (!f.scheme.ranges.isEmpty)
        let t ← (Numeric.Source.lowerTypeIn ns m.params fuel ann).toOption
        let u ← Numeric.Adapter.determine? ⟨[], f.scheme.body⟩ [] a t.val ann.span
        return ⟨p, ann, ⟨fuel, c.property⟩, free.1, key, h, free.2.1, free.2.2, f, found,
          a, ⟨b, arrow⟩, t.val, t.property, u⟩
      | _ => none
  else none

def signature (m : Matrix ns e) (ds : List (Demand w m)) : Numeric.Source.Signature :=
  ⟨m.params, ds.flatMap Demand.constraints, .bool⟩

/-- Read only the notes of an included length-class component in
the actual preceding world. No dictionary binders are introduced. -/
inductive Inventory (w : World) where
  | empty
  | installed {t r D} (inc : Component (Numeric.Class.rules t) r D) (hr : w.rules = some r)

def Inventory.notes : Inventory w → List Numeric.Class.Note
  | .empty => []
  | .installed inc hr => inc.readNotes hr

structure Body (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  matrix : Matrix ns e
  demands : List (Demand w matrix)
  inventory : Inventory w
  unqualified : ∀ a ∈ demands, (Numeric.Class.signatures inventory.notes).lookup a.key = none
  inhabited : ∃ ν, Satisfies (signature matrix demands).scheme.ranges ν
  checked : Numeric.Source.CheckedIn
    (Numeric.Class.Qualified.resolution (s := signature matrix demands) w inventory.notes ns [])
    matrix.locals matrix.body.val .bool

def checkBody (w : World) (ns : Namespace) (fuel : Nat) (e : Surface.Expr)
    (inv : Inventory w) (ranges : Bool) : Check (Body w ns e.val) := do
  let m ← (matrix ns fuel e).map ULift.up
  let ds := if ranges then (calls fuel m.down.body.val).attach.filterMap (demand? w m.down fuel) else []
  let s := signature m.down ds
  if plain : ∀ a ∈ ds, (Numeric.Class.signatures inv.notes).lookup a.key = none then
    let some ⟨ν, ok⟩ := Numeric.Adapter.witness? s.scheme.ranges | reject e.span "no witness for claim ranges"
    let id := Numeric.Class.Qualified.identifier (s := s) w inv.notes ns [] ν
    let u ← (Numeric.Source.synthUsing {} id fuel m.down.locals m.down.body {result := some .bool}).map ULift.up
    let checked ← (Numeric.Source.requireType e.span .bool u.down).map ULift.up
    return ⟨m.down, ds, inv, plain, ⟨ν, ok⟩, checked.down⟩
  else reject e.span "qualified head in a range observation"

end Silmaril.Logic.Lem.Shallow.Sized.Conditional
