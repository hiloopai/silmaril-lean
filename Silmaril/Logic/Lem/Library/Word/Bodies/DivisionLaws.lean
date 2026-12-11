module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Source
public import Silmaril.Logic.Lem.Library.Word.Bodies.Division
public import Silmaril.Logic.Lem.Library.Word.Transfer.Defs
public import Silmaril.Logic.Lem.Library.Word.Laws
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Division
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Source

/-! # Comparison of the checked division and remainder bindings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Division
open Core Elaboration Transfer
open Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (p : Numbers.Profile) (d : Division)

theorem original : occurrences (wordFiles d.inputs) false d.name = [d.binding] ∧
    (signatureFor d.name ty d.inputs).toOption.isSome := by
  cases d <;> constructor <;> lem_rfl

theorem checked : d.lower s p d.binding = .ok (d.term s p) := (success _ _).property

theorem lowered : ∃ x rhs, bindingRhs d.binding = some (x,rhs) ∧
    Lowers (d.parent s p).world d.names [] [] Fin.elim0 rhs.val ty (d.term s p).erase :=
  Bodies.Proofs.site_checked _ _ _ _ (d.checked s p)

theorem run_eq : d.run s p = binary s p.target (d.op p) :=
  Proofs.run_eq s p d

def decode (f : Den base ty) (x y : BitSeq) :=
  (iso s).symm (f (iso s x) (iso s y))

theorem meaning : decode s (d.run s p) = BitSeq.binary (d.op p) := by
  funext x y
  change (iso s).symm (d.run s p (iso s x) (iso s y)) = _
  rw [run_eq, binary_eq, Equiv.symm_apply_apply]

def replay (fs : List Surface.File) :=
  inspectWord fs d.name (d.parent s p).world.symbolEq (d.lower s p) (d.term s p)

theorem replayed {fs} (h : (d.replay s p fs).toOption.isSome) :
    (∃ q, signaturesFor d.name fs = [q] ∧ SpecifiesIn (visible false) q (plain ty)) ∧
    ∃ b, occurrences (wordFiles fs) false d.name = [b] ∧
      (∃ x rhs, bindingRhs b = some (x,rhs) ∧ Lowers (d.parent s p).world d.names [] [] Fin.elim0
        rhs.val ty (d.term s p).erase) ∧
      decode s ((d.parent s p).eval (success _ h).val.val) = BitSeq.binary (d.op p) := by
  obtain ⟨e,q,b,hb,hu⟩ := (success _ h).val.property
  rw [e] at hu ⊢
  exact ⟨q,b,hb,Bodies.Proofs.site_checked _ _ _ _ hu,d.meaning s p⟩

/-- Apply the released operation between the compiled writer and reader. -/
theorem project_eq {n} (pos : 0 < n) (x y : BitVec n) :
    project s p.target n (d.run s p (represent s p.target x) (represent s p.target y)) =
      BitVec.ofInt n (d.op p x.toInt y.toInt) :=
  Proofs.project_eq s p d pos x y

/-- Away from zero both quotients agree exactly on divisible inputs or
operands of like sign. Wrapping cannot erase a difference of one. -/
theorem machine_iff {n} (pos : 0 < n) (x y : BitVec n) (nz : y.toInt ≠ 0) :
    project s p.target n (quot.run s p (represent s p.target x) (represent s p.target y)) =
        Arithmetic.signedDivide.run x y ↔
      y.toInt ∣ x.toInt ∨ (0 ≤ x.toInt ↔ 0 ≤ y.toInt) :=
  Proofs.machine_iff s p pos x y nz

/-- At a fixed width, a nonzero HOL4 zero-divisor choice can wrap to zero. -/
theorem machine_zero_iff {n} (pos : 0 < n) (x : BitVec n) :
    project s p.target n (quot.run s p (represent s p.target x) (represent s p.target (0 : BitVec n))) =
        Arithmetic.signedDivide.run x 0 ↔
      (↑(2^n : Nat) : Int) ∣ p.quotient x.toInt 0 :=
  Proofs.machine_zero_iff s p pos x

variable (V : HOL4.FromLem.Family.Vocabulary 0)

noncomputable def hol4 := decode s (HOL4.FromLem.Family.read V (d.term s p) d.name (d.parent s p).runtime empty)

noncomputable def isabelle := decode s ((ToIsabelle.nativeEquiv (Scalar.types base) empty ty).symm
  (ToIsabelle.value (ToIsabelle.encodeTable (d.parent s p).runtime) (d.term s p) empty))

theorem hol4_eq : d.hol4 s p V = BitSeq.binary (d.op p) := by
  erw [hol4, HOL4.FromLem.Family.read_eq]
  exact d.meaning s p

theorem isabelle_eq : d.isabelle s p = BitSeq.binary (d.op p) := by
  erw [isabelle, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
  exact d.meaning s p

variable {other} (a : Representation.Shapes (Scalar.types other)) (q r : Int → Int)

/-- Independent allocations and primitive profiles. Unbounded sequences
expose every integer and prevent modular reduction from hiding a choice. -/
theorem cross_target_iff :
    d.hol4 s (.hol q r) V = d.isabelle a .isabelle ↔
      (match d with | .quot => q = fun _ => 0 | .rem => r = id) := by
  rw [hol4_eq, isabelle_eq, Proofs.binary_inj]
  exact Proofs.operator_iff d q r

theorem cross_nonzero (x y : BitSeq) (h : y.toInteger ≠ 0) :
    d.hol4 s (.hol q r) V x y = d.isabelle a .isabelle x y := by
  rw [hol4_eq, isabelle_eq]
  cases d <;> simp [BitSeq.binary, op, Numbers.Profile.quotient, Numbers.Profile.remainder, h]

/-- Transport any proposed implementation, including one that is wrong at zero. -/
def view : (BitSeq → BitSeq → BitSeq) ≃ Den base ty :=
  (iso s).arrowCongr ((iso s).arrowCongr (iso s))

private theorem view_eq (g) (f : Den base ty) : view s g = f ↔ g = decode s f :=
  (view s).eq_symm_apply.symm

def hol4Accepts (g : BitSeq → BitSeq → BitSeq) : Prop :=
  let u := d.term s p
  let X := (d.parent s p).groundModel u d.name V (view s g)
  (HOL4.kernelRoom V.ops).Sat (.mk X.toKernel) ((HOL4.FromLem.Family.define V u d.name).equation Fin.elim0).lower

def isabelleAccepts (g : BitSeq → BitSeq → BitSeq) : Prop :=
  let M := (d.parent s p).candidate (view s g)
  (ToIsabelle.Declaration.equation (define (d.term s p)) _ .fresh).valid (ToIsabelle.encodeTable M)

theorem hol4_accepts_iff (g) : d.hol4Accepts s p V g ↔ g = d.hol4 s p V := by
  erw [hol4Accepts, HOL4.sat_lower, HOL4.Model.restrict_toKernel, Site.ground_iff, hol4_eq, ← meaning]
  exact view_eq s g (d.run s p)

theorem isabelle_accepts_iff (g) : d.isabelleAccepts s p g ↔ g = d.isabelle s p := by
  erw [isabelleAccepts, Site.isabelle_candidate, isabelle_eq, ← meaning]
  exact view_eq s g (d.run s p)

/-- The two translated definitions accept the same candidates precisely
when their integer operators have the same zero-divisor behavior. -/
theorem satisfaction_iff :
    (∀ g, d.hol4Accepts s (.hol q r) V g ↔ d.isabelleAccepts a .isabelle g) ↔
      (match d with | .quot => q = fun _ => 0 | .rem => r = id) := by
  simp only [hol4_accepts_iff, isabelle_accepts_iff]
  rw [← cross_target_iff s d V a q r]
  exact ⟨fun h => (h _).mp rfl, fun h g => by rw [h]⟩

end Silmaril.Logic.Lem.Library.Word.Bodies.Division
