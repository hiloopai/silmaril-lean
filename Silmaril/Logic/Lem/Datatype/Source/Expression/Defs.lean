module

public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering

/-! # Located constructors, named selectors and record assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression

/-- Only regular, unsized members. The source judgment needs a list of
schemas, with no choice of type model, world or implementation. -/
structure Layout (gs : List Adapter.Family) (n : Nat) where
  family : {g // g ∈ gs}
  unsized : family.val.schema.header.lengths = 0
  index : family.val.schema.header.Index
  tag : family.val.schema.group.Tag index
  args : Fin family.val.schema.header.params → Ty n

section
variable {gs : List Adapter.Family} {n : Nat}

namespace Layout
variable (b : Layout gs n)
abbrev header := b.family.val.schema.header
abbrev group := b.family.val.schema.group
abbrev Slot := b.group.Slot b.index b.tag
abbrev self := (b.header.self anchor b.index).subst b.args
abbrev arg (j : b.Slot) := (b.group.args anchor b.index b.tag j).subst b.args
abbrev sig := scheme b.group b.index b.tag
abbrev key (x : String) := b.header.modulePath ++ [x]
end Layout

structure Row (gs : List Adapter.Family) (n : Nat) where
  layout : Layout gs n
  label : layout.Slot → String
  single : ∀ c, c = layout.tag
  labels : (layout.group.body layout.index).record? = some ⟨layout.tag, single, label⟩

abbrev Row.key (r : Row gs n) (j : r.layout.Slot) := r.layout.key (r.label j)

variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {ns : Namespace}
    {fs : Fields} {qs : Fin n → Site ps}

/-- A child in the unchanged local scope at its exact written position. -/
structure Operand (qs : Fin n → Site ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (a : Ty ps.length) where
  source : Surface.Expr
  index : Fin n
  site : qs index = ⟨ls, Γ, source.val, a⟩

inductive Slot (r : Row gs ps.length) (ns : Namespace) (fs : Fields)
    (base : Option (Operand qs ls Γ r.layout.self)) (j : r.layout.Slot) where
  | write (k : Fin fs.length) (key : fieldKey ns (fs.get k).1 = some (r.key j))
      (rhs : Operand qs ls Γ (r.layout.arg j)) (source : rhs.source = (fs.get k).2)
      (order : rhs.index.val = base.toList.length + k.val)
  | keep (old : Operand qs ls Γ r.layout.self) (present : base = some old)
      (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (r.key j))

variable {r : Row gs ps.length} {base : Option (Operand qs ls Γ r.layout.self)} {j : r.layout.Slot}

def Slot.position : Slot r ns fs base j → Option (Fin fs.length)
  | .write k .. => some k
  | .keep .. => none

structure Assignments (r : Row gs ps.length) (ns : Namespace) (fs : Fields)
    (base : Option (Operand qs ls Γ r.layout.self)) where
  first : ∀ old ∈ base, old.index.val = 0
  count : n = base.toList.length + fs.length
  slots : (j : r.layout.Slot) → Slot r ns fs base j
  complete : ((List.finRange _).filterMap fun j => (slots j).position).Perm (List.finRange fs.length)
  nonempty : fs ≠ []

end

/-- Constructor arguments are ordinary applications, including partial
applications. A lexical split keeps the complete path at the parent. -/
inductive Form (gs : List Adapter.Family) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | ctor {ls Γ p} (b : Layout gs ps.length) (x : String)
      (free : ls.finIdxOf? p.root.val = none) (resolved : ns.Resolves (components p) (b.key x))
      (bound : ctorKey ns p = some (b.key x)) (name : (b.group.body b.index).constructorName b.tag = some x) :
      Form gs ns ps ⟨ls, Γ, .ident p, b.sig.body.subst b.args⟩ Fin.elim0
  | split {ls Γ e a} (child : Surface.Expr) (split : Projects ns ls e child.val) :
      Form gs ns ps ⟨ls, Γ, e, a⟩ (fun _ : Fin 1 => ⟨ls, Γ, child.val, a⟩)
  | get {ls Γ p} (r : Row gs ps.length) (j : r.layout.Slot) (child : Surface.Expr)
      (key : fieldKey ns p = some (r.key j)) (last : Projects.Terminal ns ls (.field child p)) :
      Form gs ns ps ⟨ls, Γ, .field child p, r.layout.arg j⟩
        (fun _ : Fin 1 => ⟨ls, Γ, child.val, r.layout.self⟩)
  | record {ls Γ n} {qs : Fin n → Site ps} (r : Row gs ps.length) {fs}
      (base : Option (Operand qs ls Γ r.layout.self)) (xs : Assignments r ns fs base) :
      Form gs ns ps ⟨ls, Γ, .record (base.map Operand.source) fs, r.layout.self⟩ qs

end Silmaril.Logic.Lem.Datatype.Source.Expression
