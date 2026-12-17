module

import Silmaril.SSA.KrishnaswamiLift.RA.Thms
import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageExample.Thms

/-! Applications of Neel Krishnaswami's RA theorems at 2cf150ea. The program
and its postcondition are the author's. These clients combine the versioned
derivation with the existing scheduler, erasure and outcome results. -/

namespace SSA.LiftRAClient

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Standard

open Designated.SC.Std (thr specs model)
open Designated.RAV _root_.SSA.RAV

/-- A total standard typing under the restricted rules gives a total
scheduler triple after erasure and relabeling into the atomic stage. -/
theorem total_erased_stage {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx}
    {P : CAssn (thr 𝔸) []} {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : Fx}
    (d : V60339516.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸)
      (Designated.SC.Std.ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1)
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (pre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.erased.tree (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  V2cf150ea.RAV.run_tripleTotal_er_stage (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun h => h.1.1 rfl) (fun h => h.1.2 rfl) d pre

end Standard

open _root_.SSA.RAV _root_.SSA.RAV.Atomic
open Designated.RAV.Atomic

/-- The total-mode derivation with an empty axiom table gives a safety
triple on the erased machine. This triple does not assert termination. -/
theorem erased_cas :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  V2cf150ea.RAV.Atomic.CDerOn.run_triple_er_inst
    (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    (V2cf150ea.RAV.Atomic.casOnce_der (Ax := fun _ _ _ _ => False) .tot)
    (by rintro h rfl; exact ⟨rfl, rfl⟩)

/-- The frame and initial view are arbitrary. A value returned on failure is 1. -/
theorem failure_value (m : Mem 𝔸) (V : RA.View 𝔸) (B : Finset 𝔸) (y : Val 𝔸)
    (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (exit : RPoolExitsV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil PUnit.unit)), Views.init V) m
      B (Sum.inl y) V' m') :
    y = Val.num 1 := by
  rcases (RunOrder.RAV.Atomic.returns_of_triple erased_cas m V).2 _ _ _ _ exit with h | h
  · cases h
  · exact Sum.inl.inj h

end SSA.LiftRAClient
