module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Defs

/-! # Source rules for specialized introductions and record observations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- Select the shortest visible value prefix or, in a field chain, the
shortest visible field prefix. The suffix is resolved in the original scope. -/
def splitPath (test : Surface.Path → Bool) (p : Surface.Path) : Option (Surface.Path × Surface.Path) :=
  (List.range p.rest.length).findSome? fun i => do
    let left := {p with rest := p.rest.take i}
    guard (test left)
    let x :: xs := p.rest.drop i | none
    return (left, ⟨x, xs⟩)

def projection (ns : Namespace) (ls : List String) : Surface.ExprNode → Option Surface.ExprNode
  | .ident p => do
    let (q, rest) ← splitPath (fun q => (q.rest.isEmpty && ls.contains q.root.val) ||
      (ns.resolve q.root.span (components q)).isOk) p
    return .field ⟨q.root.span, .ident q⟩ rest
  | .field base p => do
    let (q, rest) ← splitPath (fun q => (fieldKey ns q).isSome) p
    return .field ⟨base.span, .field base q⟩ rest
  | _ => none

variable {D : TypeModel} {n : Nat}

def Registered (P : Prepared) (b : Branch D n) : Prop :=
  ∃ g ∈ P.families, g.schema = ⟨b.header, b.group⟩

structure Record (P : Prepared) (D : TypeModel) (n : Nat) where
  branch : Branch D n
  registered : Registered P branch
  label : branch.Slot → String
  single : ∀ c, c = branch.tag
  labels : (branch.group.body branch.index).record? = some ⟨branch.tag, single, label⟩

abbrev Fields := List (Surface.Path × Surface.Expr)

variable {P : Prepared} {F : Fragment} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {ns : Namespace} {fs : Fields}

def Record.key (R : Record P D n) (j : R.branch.Slot) := R.branch.header.modulePath ++ [R.label j]

abbrev Child (F : Fragment) (Γ : Ctx ps.length ls.length) (a : Ty ps.length) :=
  Surface.Expr × Term F Γ a

def premise {a : Ty ps.length} (x : Child F Γ a) : Premise F ps :=
  ⟨ls, Γ, x.1.val, a, x.2⟩

/-- One source occurrence for a supplied slot, or exactly the old
record for an omitted slot. No omission is possible in an introduction. -/
inductive Input (R : Record P D ps.length) (ns : Namespace) (fs : Fields)
    (base : Option (Child F Γ R.branch.self)) (j : R.branch.Slot) where
  | supplied (k : Fin fs.length) (bound : fieldKey ns (fs.get k).1 = some (R.key j))
      (value : Term F Γ (R.branch.arg j))
  | omitted (old : Child F Γ R.branch.self) (eq : base = some old)
      (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (R.key j))

namespace Input
variable {R : Record P D ps.length} {base : Option (Child F Γ R.branch.self)} {j : R.branch.Slot}

def position : Input R ns fs base j → Option (Fin fs.length)
  | .supplied k .. => some k
  | .omitted .. => none

def children : Input R ns fs base j → List (Premise F ps)
  | .supplied k _ v => [premise ((fs.get k).2, v)]
  | .omitted .. => []

def meaning (M : @Model D F) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    Input R ns fs base j → Val δ (R.branch.arg j)
  | .supplied _ _ x => x.eval M δ ρ
  | .omitted old .. => R.branch.project δ (old.2.eval M δ ρ) j

end Input

/-- The permutation accounts for every written occurrence exactly once,
even when source order differs from the declaration order. -/
structure Inputs (R : Record P D ps.length) (ns : Namespace) (fs : Fields)
    (base : Option (Child F Γ R.branch.self)) where
  slots : (j : R.branch.Slot) → Input R ns fs base j
  complete : ((List.finRange _).filterMap fun j => (slots j).position).Perm (List.finRange fs.length)
  nonempty : fs ≠ []

def Inputs.children {R : Record P D ps.length} {base : Option (Child F Γ R.branch.self)}
    (xs : Inputs R ns fs base) : List (Premise F ps) :=
  base.toList.map premise ++ (List.finRange _).flatMap fun j => (xs.slots j).children

/-- These rules constrain the denotation of the result. Child derivations
are required separately by the common linker's Lowers.step. -/
inductive Step (P : Prepared) (w : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) : Surface.ExprNode → (a : Ty ps.length) →
      Term w.frag Γ a → List (Premise w.frag ps) → Prop where
  | split {e a} (child : Child w.frag Γ a) : projection ns ls e = some child.1.val →
      Step P w ns ps ls Γ e a child.2 [premise child]
  | ctor (b : Branch w.types ps.length) {p x} (t : Term w.frag Γ (Ty.arrows b.arg b.self)) :
      Registered P b → ls.finIdxOf? p.root.val = none →
      ctorKey ns p = some (b.header.modulePath ++ [x]) →
      (b.group.body b.index).constructorName b.tag = some x →
      (letI := w.types; ∀ δ ρ xs, Curried.uncurry δ b.arg b.self (t.eval w.runtime δ ρ) xs = b.build δ xs) →
      Step P w ns ps ls Γ (.ident p) _ t []
  | get (R : Record P w.types ps.length) (j : R.branch.Slot) {p}
      (child : Child w.frag Γ R.branch.self) (t : Term w.frag Γ (R.branch.arg j)) :
      fieldKey ns p = some (R.key j) →
      (letI := w.types; ∀ δ ρ, t.eval w.runtime δ ρ = R.branch.project δ (child.2.eval w.runtime δ ρ) j) →
      Step P w ns ps ls Γ (.field child.1 p) _ t [premise child]
  | record (R : Record P w.types ps.length) {fs base} (xs : Inputs R ns fs base)
      (t : Term w.frag Γ R.branch.self) :
      (letI := w.types; ∀ δ ρ j, R.branch.project δ (t.eval w.runtime δ ρ) j =
        (xs.slots j).meaning w.runtime δ ρ) →
      Step P w ns ps ls Γ (.record (base.map Prod.fst) fs) _ t xs.children

end Silmaril.Logic.Lem.Datatype.Adapter
