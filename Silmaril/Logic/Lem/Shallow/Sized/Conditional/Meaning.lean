module

public import Silmaril.Logic.Lem.Shallow.Sized.Conditional.Defs
public import Silmaril.Logic.Lem.Shallow.Sized.Thms
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Thms

/-! # Interpret the original matrix over its admitted assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.Conditional
open Elaboration Core
open Numeric (Assignment Satisfies)
variable {w : World} {ns : Namespace} {e : Surface.ExprNode}
  (q : Body w ns e) {T : TypeModel} {r : Rules} (op : Numeric.Adapter.Operations T w r)

abbrev Body.sig := signature q.matrix q.demands
abbrev Body.Admitted := {ν // Satisfies q.sig.scheme.ranges ν}

def Body.ground (ν : q.Admitted) : Sentence w.frag :=
  letI := Numeric.Vector.types T
  ⟨_, _, Numeric.Source.ctx (s := q.sig) q.matrix.locals ν.val,
    q.checked.term.lower w.data op.vec.hom ν.val ν.property⟩

open Numeric.Source.Meaning Numeric.Class.Qualified in
def Body.Holds : Prop :=
  letI := Numeric.Vector.types T
  let M := w.runtimeAt op.types
  ∀ (ν : q.Admitted) δ ρ,
    let u := (reads op.types ν.property q.checked.lowers).choose
    let μ := values (w := w.frame) (ns := ns) op.types ν.property
      (Form.value (ds := []) (ns := ns) (notes := q.inventory.notes) (ok := ν.property) M)
    u.denote M δ (direct ν.property μ δ) (env (s := q.sig) ν.val δ q.matrix.locals ρ) = true

def Body.evaluates : Prop :=
  letI := Numeric.Vector.types T
  ∀ (ν : q.Admitted) δ ρ, q.checked.term.eval (w.runtimeAt op.types) ν.val ν.property δ ρ = true

theorem Body.source_iff : q.Holds op ↔ q.evaluates op :=
  forall_congr' fun ν => forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq
    (congrArg (· = true) ((Numeric.Class.Qualified.reads op.types ν.property q.checked.lowers).choose_spec δ ρ))

/-- Present one ordinary proposition per range. With no ranges
the curried interface has exactly its original argument list. -/
def underRanges {k} (ν : Assignment k) :
    (cs : List (Numeric.Constraint k)) → (Satisfies cs ν → Prop) → Prop
  | [], p => p (unrestricted ν)
  | c :: cs, p => ∀ h : c.holds ν, underRanges ν cs fun hs =>
      p (List.forall_mem_cons.mpr ⟨h, hs⟩)

def Body.curried : Prop :=
  letI := Numeric.Vector.types T
  allArgs (fun _ : Fin q.matrix.params.sizes.length => Nat) fun ν =>
    underRanges ν q.sig.scheme.ranges fun ok => ∀ δ,
      allArgs (fun i => Core.Val δ (Numeric.Source.ctx (s := q.sig) q.matrix.locals ν i)) fun ρ =>
        q.checked.term.eval (nativeModel w op.types) ν ok δ ρ = true

end Silmaril.Logic.Lem.Shallow.Sized.Conditional
