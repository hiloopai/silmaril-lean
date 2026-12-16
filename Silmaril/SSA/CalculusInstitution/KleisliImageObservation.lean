module

public import Silmaril.SSA.CalculusInstitution.KleisliImageObservationDefs
public import Silmaril.SSA.CalculusInstitution.ModelTransport
import Silmaril.Proofs.SSA.CalculusInstitution.KleisliImageObservation

/-!
# Satisfaction in a sequence of interpretations

A new comparison for Neel Krishnaswami's direct, label and SSA
calculi. It does not assume the projections are isomorphisms.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (Sig Eff Tm Ctx IndexedElgotFreyd Distributive Interp)

universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {E : IndexedElgotFreyd.{w} V} (I : Interp S (sequences E)) (n : ℕ)
  {Γ : Ctx S} {A : S.Ty} {ε : Eff}

/-- Includes parameterized feedback. Only the context objects require
heterogeneous equality. -/
theorem point_eval (t : Tm S ε Γ A) :
    HEq ((point I n).interp t) ((I.interp t).val n) :=
  Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.point_eval I n t

theorem point_evalP (t : Tm S .pure Γ A) :
    HEq ((point I n).interpP t) (I.interpP t) :=
  Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.point_evalP I n t

variable (V) {L L' : Language.{1, 0, 0} Sig} (F : Fragment.{v, v, u, z} L)

/-- Equality of entire computations is joint equality at all coordinates. -/
def Pointwise : Prop :=
  ∀ {S : Sig} {K : IndexedElgotFreyd.{v} V} (I : Interp S (sequences K)) (p : Equation L S),
    (F.categoricalIsos V).Holds ⟨sequences K, I⟩ p ↔
      ∀ n, (F.categoricalIsos V).Holds ⟨K, point I n⟩ p

theorem iter_pointwise (ε : Eff) : Pointwise V (iter ε) := by
  intro S K I p
  have h n := eq_iff_of_heq (point_eval I n p.lhs) (point_eval I n p.rhs)
  exact ⟨fun e n => (h n).mpr (Stationary.at_eq e n), fun e => Stationary.ext fun n => (h n).mp (e n)⟩

theorem pure_pointwise : Pointwise V pure := by
  intro S K I p
  have h n := eq_iff_of_heq (point_evalP I n p.lhs) (point_evalP I n p.rhs)
  exact ⟨fun e n => (h n).mpr e, fun e => (h 0).mp (e 0)⟩

/-- Reduce label equality to direct equality by Krishnaswami's D translation. -/
theorem lab_pointwise : Pointwise V lab := by
  intro S K I p
  exact (holds_D (world id) S ⟨⟨sequences K, I⟩⟩ p).symm.trans
    ((iter_pointwise V .imp I (toDirect S p)).trans
      (forall_congr' fun n => holds_D (world id) S ⟨⟨K, point I n⟩⟩ p))

variable {V F}

theorem Pointwise.inherited (h : Pointwise V F) (a : Lowering L' L) :
    Pointwise V (a.inherited F) :=
  fun I p => h I (a.equation _ p)

variable (V)

theorem lexical_pointwise : Pointwise V lexical :=
  Pointwise.inherited (lab_pointwise V) regionToLabel
theorem strict_pointwise : Pointwise V strictRegion :=
  Pointwise.inherited (lexical_pointwise V) strictToRegion
theorem anf_pointwise : Pointwise V anfRegion :=
  Pointwise.inherited (lexical_pointwise V) anfToRegion
theorem program_pointwise : Pointwise V program :=
  Pointwise.inherited (lexical_pointwise V) programToRegion

variable {V} {K : IndexedElgotFreyd.{v} V} (h : Pointwise V F)
include h

/-- The theory of any sequence model is the intersection of the
coordinate theories, also for equations with local links. -/
theorem sat_sequence (M : Interp S (sequences K)) (p : Sentence L S) :
    ((F.categoricalIsos V).room S).Sat ⟨sequences K, M⟩ p ↔
      ∀ n, ((F.categoricalIsos V).room S).Sat ⟨K, point M n⟩ p :=
  (h (restrict p.link M) p.equation).trans (forall_congr' fun n =>
    iff_of_eq (congrArg (fun X => (F.categoricalIsos V).Holds ⟨K, X⟩ p.equation)
      (point_restrict M n p.link)))

theorem sat_constant (M : Interp S K) (p : Sentence L S) :
    ((F.categoricalIsos V).room S).Sat ⟨sequences K, constantInterp K M⟩ p ↔
      ((F.categoricalIsos V).room S).Sat ⟨K, M⟩ p :=
  (sat_sequence h (constantInterp K M) p).trans ⟨fun a => a 0, fun a _ => a⟩

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
