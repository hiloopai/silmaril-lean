module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators
public import Silmaril.Logic.Lem.Library.Word.Bodies.DivisionLaws
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Sequences

/-! # Interpreting the two optional tags and the higher-order operators -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators.Proofs
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a : Ty 0}
variable (s : Representation.Shapes (D d))

variable (rd : Decoder d s) (wr : Encoder d s) (C : Ctors d s)

theorem conversions_eq (e : Exports (world d)) (valid : (methods? d s e).isSome) :
    eval d (mono e.decode) = decodeV d s ∧ eval d (mono e.encode) = encodeV d s := by
  have h := ((methods? d s e).get valid).property
  constructor
  · funext x
    obtain ⟨b, rfl⟩ := s.iso.surjective x
    unfold decodeV; rw [Equiv.symm_apply_apply]
    exact congrFun (congrArg (fun (x : Native) => x.decode) h) b
  · funext l i
    obtain ⟨a, rfl⟩ := (option d s .nat).surjective l
    unfold encodeV; erw [Equiv.symm_apply_apply]
    apply s.iso.symm_apply_eq.mp
    exact congrFun (congrFun (congrArg (fun (x : Native) => x.encode) h) a) i

theorem width_eq (x y : BitSeq) :
    widthV d s (option d s .nat x.len) (option d s .nat y.len) = option d s .nat (BitSeq.joinLen x y) := by
  unfold widthV testF itemF BitSeq.joinLen
  dsimp only; erw [Linked.Proofs.tag, Linked.Proofs.tag]
  cases x.len with
  | none => rfl
  | some m =>
    cases y.len with
    | none => rfl
    | some n =>
      erw [Linked.Proofs.get, Linked.Proofs.get]
      change option d s .nat (some (if decide (n ≤ m) then m else n)) = option d s .nat (some (max m n : Nat))
      by_cases h : n ≤ m <;> simp [h, max_comm m n, max_def]

theorem len_eq (x : val d seq) : (payload d s x).1 = option d s .nat (s.iso.symm x).len := by
  obtain ⟨b, rfl⟩ := s.iso.surjective x
  rw [Linked.Proofs.pull_iso, Equiv.symm_apply_apply]

theorem combine_eq (u v : val d seq) :
    widthV d s (payload d s u).1 (payload d s v).1 = option d s .nat (BitSeq.joinLen (s.iso.symm u) (s.iso.symm v)) := by
  rw [len_eq, len_eq]; exact width_eq d s _ _

theorem encode_eq (n : Option Nat) (i : Int) : encodeV d s (option d s .nat n) i = s.iso (BitSeq.fromInteger n i) := by
  unfold encodeV; erw [Equiv.symm_apply_apply]

theorem unary_eq : (unary d s rd wr).closed = lift₁ d s := by
  funext f x
  exact (congrArg (fun z => encodeV d s z (f (decodeV d s x))) (len_eq d s x)).trans
    (encode_eq d s _ _)

theorem binary_eq : (binary d s rd wr C).closed = lift₂ d s := by
  funext f u v
  exact (congrArg (fun z => encodeV d s z (f (decodeV d s u) (decodeV d s v))) (combine_eq d s u v)).trans
    (encode_eq d s _ _)

theorem limit_min : (limit d false).closed = (min : Int → Int → Int) := by
  change (fun (a b : Int) => if decide (a ≤ b) then a else b) = _
  funext x y; simp [min_def]
theorem limit_max : (limit d true).closed = (max : Int → Int → Int) := by
  change (fun (a b : Int) => if decide (b ≤ a) then a else b) = _
  funext x y; simp [max_comm x y, max_def]

theorem binary_standard {base} (s : Representation.Shapes (Scalar.types base))
    (V : HOL4.FromLem.Family.Vocabulary 0) (o : Op) :
    BitSeq.binary (o.integer (profile .hol)) = BitSeq.binary (o.integer (profile .isabelle)) := by
  cases o with
  | division z =>
    have h := (z.cross_target_iff s V s (fun _ => 0) id).mpr (by cases z <;> rfl)
    rw [Bodies.Division.hol4_eq, Bodies.Division.isabelle_eq] at h
    exact h
  | _ => rfl

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Operators.Proofs
