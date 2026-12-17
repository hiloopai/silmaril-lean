module

import Silmaril.SSA.KrishnaswamiStartedRA.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Thms
import Silmaril.SSA.KrishnaswamiStartedTotal.Compatibility.Thms
import Silmaril.SSA.NativeRATotal.Thms

/-!
# Guarded validity and a returning native schedule

Independent Silmaril client of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
[total RA theorem](../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
Only the last step, extracting an exit from a triple, uses `NativeRATotal`.
-/

namespace SSA.StartedRAClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

noncomputable section

/-- Silmaril compatibility. Keep the same region, input and post when migrating
from the earlier hereditary relation to the one guarded by fitting starts. -/
theorem migrate {A : Type} [DecidableEq A] [Infinite A] {L : Sig} {B : L.BaseDes} {N : L.ThrDes}
    {V : Type} [NomSepAlg A V] {I : Model A B V} {T : ThrModel I.toInterpretation N}
    {Mem : Type} [NomSepAlg A Mem] (R : RAV.Over I.Mt Mem)
    {l : L.LTy} {Γ : Ctx L} {ξ : Comp Γ} {K : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : (TotalMode.Ref.raTotCl R T).ValidReg K r P) :
    (V933cfb5a.Ref.raTotCl R T).ValidReg K r P :=
  (V933cfb5a.Ref.raTotCl_validReg_sc R).2
    (StartedTotal.validReg_of_legacy ((TotalMode.Ref.raTotCl_validReg_sc R).1 h))

private abbrev history (A : Type) [DecidableEq A] [Infinite A] :
    RAV.Over (model A).Mt (RAV.Mem A) := RAV.overT A

private abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif
private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => absurd rfl h

private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev Der := TotalMode.Ref.CDerOn (specs ℕ).lift (TotalMode.SC.Std.eff ℕ) (ax ℕ) rules
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private theorem seven : Der (.reg .tot lty7 exit7 entry Fx.one) := by
  unfold exit7 lty7 post7
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ p hp => ?_
  refine ⟨p, emp, hp, ⟨?_, rfl, rfl⟩, join_emp p⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private theorem admitted : ∀ w ∈ ({emp} : Set (Heap ℕ)),
    (((w, emp), Obs.obs ⊤ ∅) : LPart ℕ (Heap ℕ) (thr ℕ).Fml) ∈ entry.sat .unit := by
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- A closed native statement with an inhabited precondition and the return post for 7. -/
def SevenTriple : Prop :=
  (history ℕ).PoolTripleTotalV (St.init ((exit7 (𝔸 := ℕ) (Γ := [])).den .unit).forget)
    ((history ℕ).upPre {emp}) (RAV.plusR ((history ℕ).upQ (fun _ => exitPostT post7) ∅))

/-- Two proofs with different readings of totality at the same standard statement. -/
theorem guardedSeven : SevenTriple :=
  V933cfb5a.RAV.run_tripleTotal_std uniform seven admitted

theorem levelSeven : SevenTriple :=
  V933cfb5a.RAV.run_tripleTotal_std_lvl uniform seven admitted

/-- Interpret the allocate/read/free equation at either flag. The pool equality
transports hereditary validity at the precise post for 7. -/
theorem allocation (b : Bool) :
    (V933cfb5a.Ref.raTotCl (history ℕ) (thr ℕ)).ValidReg lty7 prog3 entry := by
  have eqn : Der (.eqReg b lty7 prog3 exit7 entry) :=
    (Va743ddf4.SC.Std.prog3_eq b).mono fun _ _ h => h.2.2
  have valid := (V933cfb5a.RAV.sound_ra_std uniform seven).1
  apply (V933cfb5a.Ref.raTotCl_validReg_sc (history ℕ)).2
  exact SSA.V5f8fd950.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (V933cfb5a.RAV.sound_ra_std uniform eqn) ((V933cfb5a.Ref.raTotCl_validReg_sc (history ℕ)).1 valid)

/-- Every admitted framed RA start satisfies the native total triple. -/
theorem allocationNative (b : Bool) :
    RAV.RPoolTripleTotalV (history ℕ).MR (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget)
      ((history ℕ).upPre {emp}) (RAV.plusR ((history ℕ).upQ (fun _ => exitPostT post7) ∅)) :=
  V933cfb5a.Ref.raTotCl_run_tripleTotal_ra (history ℕ) not_blocked (allocation b) admitted

/-- The canonical lift admits the empty SC heap. An RA schedule actually returns. -/
theorem allocationReturns (b : Bool) :
    ∃ B x V m, RAV.RPoolExitsV (history ℕ).MR
      (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget, RAV.Views.init ((history ℕ).vlift emp))
      ((history ℕ).lift emp) B x V m :=
  NativeRATotal.exists_exit (history ℕ) (allocationNative b)
    ⟨(history ℕ).erase_lift emp, (history ℕ).cur_lift emp⟩ (join_emp _)

end
end SSA.StartedRAClient
