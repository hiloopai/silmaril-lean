module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Operation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Combine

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
  case binaryOp | combine =>
    funext f u v
    obtain ⟨x,rfl⟩ := (iso s).surjective u
    obtain ⟨y,rfl⟩ := (iso s).surjective v
    dsimp only [reference]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    first | exact binary_eq s t f x y | exact Bodies.Proofs.combine_eq s t f x y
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

end Silmaril.Logic.Lem.Library.Word.Bodies.Operation.Proofs

namespace Silmaril.Logic.Lem.Library.Word.Bodies.Site.Proofs
open Core Elaboration
variable {base} {s : Representation.Shapes (Scalar.types base)} {t}
  (w : Site s t) {a : Ty 0} (u : Body w.world.frag ⟨0,a⟩) (stem : String)
variable (V : HOL4.FromLem.Family.Vocabulary 0)
local notation "H" => HOL4.FromLem.Family.define V u stem

theorem hol4_iff (X : HOL4.Model (H).target)
    (red : X.reduct (H).inclusion = HOL4.FromLem.Family.parent V u w.runtime empty) :
    ((H).equation Fin.elim0).closed X = true ↔ HEq (((H).ref Fin.elim0).closed X) (w.eval u) := by
  let _ := Scalar.types base
  have agrees := HOL4.FromLem.Family.meaning_agrees V u stem w.runtime empty
  have e : HEq ((H).meaning (X.reduct (H).inclusion) Fin.elim0) (w.eval u) :=
    (congrArg (fun M => HEq ((H).meaning M Fin.elim0) (w.eval u)) red).mpr
      agrees
  erw [HOL4.Definition.equation_iff]
  exact ⟨fun h => (heq_of_eq h).trans e, fun h => eq_of_heq (h.trans e.symm)⟩

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) (w.world.frag.sum (single ⟨0,a⟩)))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable w.runtime) :
    (ToIsabelle.Declaration.equation (define u) _ .fresh).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty a (w.eval u) := by
  erw [ToIsabelle.Declaration.equation_iff, red]
  have agrees : ToIsabelle.value (ToIsabelle.encodeTable w.runtime) u empty =
      ToIsabelle.nativeEquiv (Scalar.types base) empty a (w.eval u) := by
    erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable]; rfl
  constructor
  · exact fun h => (h empty).trans agrees
  · intro h δ
    rw [Subsingleton.elim δ empty]
    exact h.trans agrees.symm

end Silmaril.Logic.Lem.Library.Word.Bodies.Site.Proofs
