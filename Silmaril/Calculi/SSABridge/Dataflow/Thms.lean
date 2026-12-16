module

public import Silmaril.Calculi.SSABridge.Dataflow.Readback
public import Silmaril.Calculi.SSABridge.Dataflow.Purity
public import Silmaril.Calculi.SSABridge.Dataflow.Counter
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Counter

/-!
# Exact native Let equations and the boundaries of duplication and serialization

New Silmaril results for Neel Krishnaswami's λ_iter and λ_lab.
See the adjacent guide for the signature, images and source references.
-/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope Program

namespace Plan

variable {P E : Type} (f : P) (a : Plan P E)

/-- A sharp form of the purity restriction on let-β for this argument
position. No inhabitedness or decidable equality of alphabets is needed. -/
theorem share_normal_iff :
    (expr (.share f a)).normal = (expr (.node f a a)).normal ↔ a.pure := by
  cases h : a.pure <;> simp [Program.normal, Plan.normal, h]

theorem duplicate_iff : SSA.Eqv (share f a).source (node f a a).source ↔ a.pure :=
  ((expr (.share f a)).source_iff (expr (.node f a a))).trans (share_normal_iff f a)

theorem par_duplicate_iff :
    LetParIter.Equiv false .nil (share f a).typing (node f a a).typing ↔ a.pure :=
  ⟨fun h => (share_normal_iff f a).mp ((expr (.share f a)).normal_of_par (expr (.node f a a)) h),
    fun h => .letBeta a.typing (.op (f := Op.pure (S := sig P E) f) (.pair (.bv (i := 0)) (.bv (i := 0))))
      (a.par_pure h)⟩

end Plan

namespace Counter

theorem concurrent_run : run concurrent = Part.some (0, 2) := Proofs.Dataflow.concurrent_run

theorem serial_run : run serial = Part.some (1, 2) := Proofs.Dataflow.serial_run

/-- Identical source syntax and λ_lab regions can conceal a natively
inequivalent fork if the purity guard is dropped. -/
theorem separation :
    concurrent.admitted = false ∧ concurrent.source = serial.source ∧
      SSA.LEqv concurrent.region serial.region ∧
      ¬ LetParIter.Equiv false .nil concurrent.typing serial.typing :=
  ⟨rfl, rfl, .refl _, Proofs.Dataflow.fork_ne_serial⟩

/-- The fork lies outside even the equational closure of the admitted
parallel image. Equality would force the serial normal representative. -/
theorem outside_image (x : Program Unit Unit Γ) (hx : x.admitted) :
    ¬ LetParIter.Equiv false .nil concurrent.typing x.typing := by
  intro h
  have eq : serial.normal = x.normal := concurrent.normal_of_par x h
  exact Proofs.Dataflow.fork_ne_serial (h.trans ((serial.par_iff x rfl hx).mpr eq).symm)

end Counter
end Silmaril.Calculi.SSABridge.Dataflow
