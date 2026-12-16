module

public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.MixedDerivations.Stage.Thms
public import Silmaril.SSA.MixedSafety.CellTest.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase.Thms
import Silmaril.Proofs.SSA.MixedDesignations.Policy

public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} (I : Interpretation 𝔸 B (State 𝔸 F))

theorem current_iff (V : RA.View 𝔸) (m : Atomic.CMem 𝔸 F) :
    MixedDerivations.Current V m ↔ Atomic.CurC V m := Iff.rfl

theorem logical_eq (m : Atomic.CMem 𝔸 F) : logical m = Atomic.eraseC m := rfl

/-- Applying a closed thread or lock formula keeps the logical
cells and all tokens. The view must cover the holding. -/
theorem meaning_iff {N : S.ThrDes} (T : ThrModel I N) (φ : T.Fml)
    (V : RA.View 𝔸) (p : Atomic.APart 𝔸 F T.Fml) :
    p ∈ MixedDerivations.meaning (packThreads T).sem φ V ↔
      (Atomic.eraseC p.1, p.2) ∈ T.sem φ ∧ Atomic.CurC V p.1 := Iff.rfl

/-- Test the policy of the original interpretation on its own state algebra. -/
theorem observations_of_noCell (h : ∀ A P, I.Observable A P → Atomic.NoCell P) :
    MixedDerivations.Observations (pack I) :=
  MixedDerivations.observations_of_noCell h

/-- Restating even at the same algebra resets the policy. A unit
family asking for a cell would then be licensed despite having no
witness on the physical state. -/
theorem restate_not_visible (q : F) (l : 𝔸) :
    ¬ Silmaril.SSA.MixedDerivations.Observations (pack (I.restate (State 𝔸 F))) :=
  Proofs.SSA.MixedDesignations.restate_not_visible I q l

end Silmaril.SSA.MixedDesignations
