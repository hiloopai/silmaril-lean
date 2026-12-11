module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Source
public import Silmaril.Logic.Lem.Library.Word.Transfer.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Combine
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Source

/-! # The four compiled Word bitwise functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Transfer
open Shallow
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
set_option maxRecDepth 60000

/-- The function need not be symmetric. Each side supplies its own padding bit. -/
theorem combine_eq (f : Bool → Bool → Bool) (x y : BitSeq) :
    combine s t f (iso s x) (iso s y) = iso s (BitSeq.combine f x y) :=
  Proofs.combine_eq s t f x y

namespace Bitwise
variable (op : LogicOp)

theorem original : occurrences (wordFiles source.val) false (name op) = [binding op] := by
  cases op <;> lem_rfl

theorem checked : lower s t (binding op) = .ok (term s t op) := (success _ _).property

def Lowered (b : Recursion.Source.Binding) :=
  ∃ x rhs, bindingRhs b = some (x,rhs) ∧
    Lowers (parent s t).world names [] [] Fin.elim0 rhs.val ty (term s t op).erase

theorem lowered : Lowered s t op (binding op) :=
  Proofs.site_checked _ _ _ _ (checked s t op)

theorem run_eq : run s t op = combine s t (BitSeq.logical op) :=
  Proofs.bitwise_eq s t op

theorem meaning : run s t op = binaryView s (BitSeq.combine (BitSeq.logical op)) := by
  rw [run_eq]
  exact congrFun (Operation.meaning s t .combine) (BitSeq.logical op)

/-- These three source aliases have no separate val. Check the complete
binding at its inferred ground type. -/
def replay (fs : List Surface.File) :=
  inspect (wordFiles fs) false (name op) (parent s t).world.symbolEq (lower s t) (term s t op)

theorem replayed {fs} (h : (replay s t op fs).toOption.isSome) :
    ∃ b, occurrences (wordFiles fs) false (name op) = [b] ∧ Lowered s t op b ∧
      (parent s t).eval (success _ h).val.val = binaryView s (BitSeq.combine (BitSeq.logical op)) := by
  obtain ⟨e,b,hb,hu⟩ := (success _ h).val.property
  rw [e] at hu ⊢
  exact ⟨b,hb,Proofs.site_checked _ _ _ _ hu,meaning s t op⟩

/-- Compare even unbounded or unnormalized inputs, of different lengths,
at any common observation width. -/
theorem project_eq (n : Nat) (x y : Den base seq) :
    project s t n (run s t op x y) = op.run (project s t n x) (project s t n y) := by
  obtain ⟨a,rfl⟩ := (iso s).surjective x; obtain ⟨b,rfl⟩ := (iso s).surjective y
  simp only [run_eq, combine_eq, project, readSeq_eq]
  exact BitSeq.combine_machine op a b n

variable (V : HOL4.FromLem.Family.Vocabulary 0) (g : BitSeq → BitSeq → BitSeq)

theorem hol4_iff :
    (HOL4.kernelRoom V.ops).Sat (.mk ((parent s t).groundModel (term s t op) (name op) V (binaryView s g)).toKernel)
      ((HOL4.FromLem.Family.define V (term s t op) (name op)).equation Fin.elim0).lower ↔
      g = BitSeq.combine (BitSeq.logical op) := by
  erw [HOL4.sat_lower, HOL4.Model.restrict_toKernel, Site.ground_iff, ← run, meaning]
  exact (binaryView s).injective.eq_iff

theorem isabelle_iff :
    (ToIsabelle.Declaration.equation (define (term s t op)) _ .fresh).valid
      (ToIsabelle.encodeTable ((parent s t).candidate (binaryView s g))) ↔
      g = BitSeq.combine (BitSeq.logical op) := by
  erw [Site.isabelle_candidate, ← run, meaning]
  exact (binaryView s).injective.eq_iff

theorem cross_target {other} (a : Representation.Shapes (Scalar.types other)) :
    (HOL4.kernelRoom V.ops).Sat (.mk ((parent s .hol).groundModel (term s .hol op) (name op) V (binaryView s g)).toKernel)
      ((HOL4.FromLem.Family.define V (term s .hol op) (name op)).equation Fin.elim0).lower ↔
    (ToIsabelle.Declaration.equation (define (term a .isabelle op)) _ .fresh).valid
      (ToIsabelle.encodeTable ((parent a .isabelle).candidate (binaryView a g))) :=
  (hol4_iff s .hol op V g).trans (isabelle_iff a .isabelle op g).symm

end Bitwise
end Silmaril.Logic.Lem.Library.Word.Bodies
