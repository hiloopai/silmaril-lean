module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions

/-! # Target equations with the recursive symbol left uninterpreted -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration

inductive Recurrence where
  | accumulator | digits

namespace Recurrence

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def ty : Recurrence → Ty 0
  | .accumulator => auxTy
  | .digits => digitsTy

def parent : Recurrence → Site s t
  | .accumulator => integerSite s t
  | .digits => naturalSite s t

def body (r : Recurrence) : Body (r.parent s t).world.frag ⟨0,r.ty.arr r.ty⟩ :=
  match r with
  | .accumulator => stepTerm s t
  | .digits => digitTerm s t

def reference (base : TypeModel) (r : Recurrence) : Den base r.ty :=
  match r with
  | .accumulator => fun (i : Int) (xs : List Bool) => xs.foldl (fun (n : Int) b => n * 2 + b.toInt) i
  | .digits => fun (a : List Bool) (n : Nat) => a.reverse ++ BitSeq.digits n

variable (r : Recurrence)

theorem fixed_iff (f : Den base r.ty) :
    (r.parent s t).eval (r.body s t) f = f ↔ f = r.reference base := by
  cases r
  · exact step_iff s t f
  · exact digitStep_iff s t f

abbrev extended := (r.parent s t).world.frag.sum (single ⟨0,r.ty⟩)

def lhs : Body (r.extended s t) ⟨0,r.ty⟩ := Recursion.Spine.self _
def rhs : Body (r.extended s t) ⟨0,r.ty⟩ := .app ((r.body s t).map Hom.left) (r.lhs s t)

def isabelle := ToIsabelle.Judgment.ofAssertion (ToIsabelle.comparison (r.lhs s t) (r.rhs s t))

open HOL4.FromLem in
def hol4 {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H) : HOL4.Sentence H :=
  .eq ((closed L (r.lhs s t)).subst Fin.elim0) ((closed L (r.rhs s t)).subst Fin.elim0)

end Recurrence
end Silmaril.Logic.Lem.Library.Word.Bodies
