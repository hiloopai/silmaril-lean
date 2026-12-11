module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Operation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Operation.Proofs
open Core Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (d : Operation)

theorem meaning : (d.parent s t).eval (d.term s t) = d.reference s := by
  cases d
  case fromList => exact funext (from_eq s t)
  case clean | invert | read =>
    funext u
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    dsimp only [reference]; rw [Equiv.symm_apply_apply]
    first | exact clean_eq s t x | exact invert_eq s t x | exact readSeq_eq s t x
  case listBits =>
    funext n u
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    dsimp only [reference]; rw [Equiv.symm_apply_apply]
    exact toList_eq s t x n
  case unaryOp =>
    funext f u
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    dsimp only [reference]; rw [Equiv.symm_apply_apply]
    exact unary_eq s t f x
  case binaryOp =>
    funext f u v
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    obtain ⟨y,rfl⟩ := (iso s).surjective v
    dsimp only [reference]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact binary_eq s t f x y
  case resize =>
    funext v u
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    obtain ⟨n,rfl⟩ := (option s .nat).surjective v
    dsimp only [reference]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact resize_eq s t x n
  case readList => exact funext fun x => readBits_eq s t x.1 x.2
  case writeList => exact funext (writeBits_eq s t)
  case write =>
    funext v i
    obtain ⟨n,rfl⟩ := (option s .nat).surjective v
    dsimp only [reference]; rw [Equiv.symm_apply_apply]
    exact writeSeq_eq s t i n

  all_goals
    funext u n
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    dsimp only [reference]; rw [Equiv.symm_apply_apply]
  case left => exact shl_eq s t x n
  case right => exact shr_eq s t x n
  case shift => exact shift_eq s t x n

variable (V : HOL4.FromLem.Family.Vocabulary 0)
local notation "H" => HOL4.FromLem.Family.define V (d.term s t) d.name

theorem hol4_iff (X : HOL4.Model (H).target)
    (red : X.reduct (H).inclusion = HOL4.FromLem.Family.parent V (d.term s t) (d.parent s t).runtime empty) :
    ((H).equation Fin.elim0).closed X = true ↔ HEq (((H).ref Fin.elim0).closed X) (d.reference s) := by
  let _ := Scalar.types base
  have a := HOL4.FromLem.Family.meaning_agrees V (d.term s t) d.name (d.parent s t).runtime empty
  have e : HEq ((H).meaning (X.reduct (H).inclusion) Fin.elim0) (d.reference s) :=
    (congrArg (fun M => HEq ((H).meaning M Fin.elim0) (d.reference s)) red).mpr
      (a.trans (heq_of_eq (meaning s t d)))
  erw [HOL4.Definition.equation_iff]
  exact ⟨fun h => (heq_of_eq h).trans e, fun h => eq_of_heq (h.trans e.symm)⟩

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) ((d.parent s t).world.frag.sum (single ⟨0,d.ty⟩)))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (d.parent s t).runtime) :
    (ToIsabelle.Declaration.equation (define (d.term s t)) _ .fresh).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty d.ty (d.reference s) := by
  erw [ToIsabelle.Declaration.equation_iff, red]
  have a : ToIsabelle.value (ToIsabelle.encodeTable (d.parent s t).runtime) (d.term s t) empty =
      ToIsabelle.nativeEquiv (Scalar.types base) empty d.ty (d.reference s) := by
    erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, ← meaning s t d]; rfl
  constructor
  · exact fun h => (h empty).trans a
  · intro h δ
    rw [Subsingleton.elim δ empty]
    exact h.trans a.symm

end Silmaril.Logic.Lem.Library.Word.Bodies.Operation.Proofs
