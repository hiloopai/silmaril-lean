module

public import Silmaril.Logic.Lem.Library.Word.Bodies.PaddingLaws
public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions
public import Silmaril.Logic.HOL4.FromLem.Family.Definition

/-! # Target equations with the recursive symbol left uninterpreted -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration

/-- Interpret a new monomorphic symbol, without assuming any equation. -/
def constantModel {base} {a : Ty 0} (f : Den base a) : @Model (Scalar.types base) (single ⟨0,a⟩)
  | _, .fresh, δ => (Subsingleton.elim empty δ) ▸ f

inductive Recurrence where
  | accumulator | digits | padding

namespace Recurrence

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def ty : Recurrence → Ty 0
  | .accumulator => auxTy
  | .digits => digitsTy
  | .padding => padTy

def parent : Recurrence → Site s t
  | .accumulator => integerSite s t
  | .digits => naturalSite s t
  | .padding => padSite s t

def body (r : Recurrence) : Body (r.parent s t).world.frag ⟨0,r.ty.arr r.ty⟩ :=
  match r with
  | .accumulator => stepTerm s t
  | .digits => digitTerm s t
  | .padding => padTerm s t

abbrev Native : Recurrence → Type
  | .accumulator => Int → List Bool → Int
  | .digits => Digits
  | .padding => Pad

def view (base : TypeModel) (r : Recurrence) : r.Native ≃ Den base r.ty :=
  match r with
  | .accumulator | .digits | .padding => Equiv.refl _

def algorithm (r : Recurrence) : r.Native :=
  match r with
  | .accumulator => fun (i : Int) (xs : List Bool) => xs.foldl (fun (n : Int) b => n * 2 + b.toInt) i
  | .padding => fun n b xs => BitSeq.boolList n ⟨none,b,xs⟩
  | .digits => fun (a : List Bool) (n : Nat) => a.reverse ++ BitSeq.digits n

def reference (base : TypeModel) (r : Recurrence) : Den base r.ty := r.view base r.algorithm

variable (r : Recurrence)

theorem fixed_iff (f : Den base r.ty) :
    (r.parent s t).eval (r.body s t) f = f ↔ f = r.reference base := by
  cases r <;> first | exact step_iff s t f | exact digitStep_iff s t f | exact pad_iff s t f

abbrev extended := (r.parent s t).world.frag.sum (single ⟨0,r.ty⟩)

def candidate (f : Den base r.ty) : @Model (Scalar.types base) (r.extended s t) :=
  @Model.sum (Scalar.types base) _ _ (r.parent s t).runtime (constantModel f)

def lhs : Body (r.extended s t) ⟨0,r.ty⟩ := Recursion.Spine.self _
def rhs : Body (r.extended s t) ⟨0,r.ty⟩ := .app ((r.body s t).map Hom.left) (r.lhs s t)

def isabelle := ToIsabelle.Judgment.ofAssertion (ToIsabelle.comparison (r.lhs s t) (r.rhs s t))

open HOL4.FromLem in
def hol4 {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H) : HOL4.Sentence H :=
  .eq ((closed L (r.lhs s t)).subst Fin.elim0) ((closed L (r.rhs s t)).subst Fin.elim0)

open HOL4.FromLem.Family
variable (V : Vocabulary 0)

abbrev layout := automatic V (r.rhs s t)

/-- Reuse the argument of the application to the recursive candidate.
Both occurrences therefore denote the same named HOL4 constant. -/
def recursiveSlot : HOL4.Term (r.layout s t V).sig [] (V.ground r.ty) :=
  let f := (r.body s t).map (Hom.left (G := single ⟨0,r.ty⟩))
  emit (r.layout s t V) (0 + (ToHOL.refs f).length) (r.lhs s t)
    (Segment.right (Segment.whole (ToHOL.refs f ++ ToHOL.refs (r.lhs s t)))) (Δ := []) fun i => i.elim0

def ground : HOL4.Sentence (r.layout s t V).sig :=
  .eq (r.recursiveSlot s t V) (HOL4.FromLem.Family.body V (r.rhs s t))

noncomputable def groundModel (f : Den base r.ty) : HOL4.Model (r.layout s t V).sig :=
  HOL4.FromLem.Family.parent V (r.rhs s t) (r.candidate s t f) empty

end Recurrence
end Silmaril.Logic.Lem.Library.Word.Bodies
