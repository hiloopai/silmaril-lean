module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
A Silmaril client of Neel Krishnaswami’s 113-rule calculus after 75aa5910.
-/

namespace SSA.JointClient75aa5910

open Nom SepAlg
open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A single derived SC rewrite gives total guarantees on both schedulers
while admitting unrestricted uniformity at false. -/
example {R : Bool → V029ee33c.Ref.CRule → Prop}
    (off : ¬ R true .fixUnif) (hA : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : V029ee33c.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : V029ee33c.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) ∧
    (RAV.overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((RAV.overT 𝔸).upPre Pre) (RAV.plusR ((RAV.overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) := by
  have hu : R true .fixUnif → (poolEqRuns 𝔸).Unif := fun hb => (off hb).elim
  have he := Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue hu hA hEE heq
  have hv := (Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue hu hA hEE ht).1
  have hr := V5f8fd950.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 he hv
  exact ⟨V933cfb5a.SC.Std.scTotCl_run_tripleTotal_std hr hPre,
    V933cfb5a.Ref.scTotCl_run_tripleTotal_ra (T := thr 𝔸) (RAV.overT 𝔸) not_blocked hr hPre⟩

private def rules (b : Bool) (r : V029ee33c.Ref.CRule) : Prop :=
  r ≠ .acquire1 ∧ (b = true → r ≠ .fixUnif ∧ r ≠ .eqEffectReg ∧ r ≠ .eqEffectLab)

example : rules false .fixUnif ∧ rules false .roInvTot ∧ rules true .fixUnifN ∧
    (¬ rules true .fixUnif) ∧ (∀ b, ¬ rules b .acquire1) ∧
    ¬ rules true .eqEffectReg ∧ ¬ rules true .eqEffectLab := by
  simp [rules]

end SSA.JointClient75aa5910
