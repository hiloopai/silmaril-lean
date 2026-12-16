module

public import Silmaril.SSA.AtomicStageAdequacy.Fresh.Thms
public import Silmaril.SSA.AtomicStageAdequacy.Match.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.WorldExit.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.World

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open Silmaril.SSA.MixedSCBounds (sc sc_below sc_equivariant)
open scoped ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Z : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g z : APart 𝔸 Fam Fml} {D B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
  {c : St 𝔸 (gsigW 𝔸 Fam) X × Views 𝔸} {m n : Mem 𝔸}
  {d : WData 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X}

/-- Refine Krishnaswami's Good.exits_frame on the physical pool.
The original frame is a factor of the *same* final world in which
the main thread owns the postcondition. Its view grows and the
representative is an actual run avoiding any prescribed names. -/
theorem framed_exit (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b)
    (hw : AGoodW sem app Q Z g D c.1 c.2 m d z) (hx : RPoolExitsV (machW 𝔸 Fam) c m B x V n)
    (F : Finset 𝔸) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (E : Finset 𝔸) (t own whole : APart 𝔸 Fam Fml),
      Res.mk B (x, V, n) = Res.mk C (y, U, whole.1.1) ∧
      RPoolExitsV (machW 𝔸 Fam) c m C y U whole.1.1 ∧ Disjoint C F ∧ c.2.view Thr.main ≤ U ∧
      D ⊆ E ∧ Join own g whole ∧ SSA.Sub t own ∧ (y, U, t) ∈ Q E :=
  Proofs.SSA.AtomicStageAdequacy.framed_exit hQ hZ hw hx F

/-- At a strong SC exit, replay both schedulers at the *same*
fresh names, result and projected heap. The RA part satisfying
the postcondition occupies the complement of the original frame. -/
theorem matched_frame (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b)
    (hw : AGoodW sem app Q Z g D c.1 c.2 m d z) {h : Heap 𝔸}
    (hx : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits c.1 (erase m) B x h) (F : Finset 𝔸) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (E : Finset 𝔸) (t own whole : APart 𝔸 Fam Fml),
      Res.mk B (x, h) = Res.mk C (y, erase whole.1.1) ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits c.1 (erase m) C y (erase whole.1.1) ∧
      RPoolExitsV (machW 𝔸 Fam) c m C y U whole.1.1 ∧ Disjoint C F ∧ c.2.view Thr.main ≤ U ∧
      D ⊆ E ∧ Join own g whole ∧ SSA.Sub t own ∧ (y, U, t) ∈ Q E :=
  Proofs.SSA.AtomicStageAdequacy.matched_frame hQ hZ hw hx F

end Silmaril.SSA.AtomicStageAdequacy
