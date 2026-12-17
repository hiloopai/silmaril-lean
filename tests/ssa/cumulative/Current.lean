module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
Silmaril clients of the two editions of Neel Krishnaswami's SSA-v2.
Keep the rule predicates and the meanings of total validity explicit.
-/

namespace SSA.JointClient1eb1e67f

open Nom SepAlg
open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- After their guards the two versions have the same remaining arguments
and the same conclusions. The later versions can also admit roInv. -/
example {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, ¬ R b .fixUnif) (hRo : ∀ b, ¬ R b .roInv) :
    @Va743ddf4.SC.Std.CDerOn.run_tripleTotal_below_std_noRo 𝔸 _ _ R hU hRo =
      @Va743ddf4.SC.Std.CDerOn.run_tripleTotal_below_std_noUnif 𝔸 _ _ R hU ∧
    @Va743ddf4.RAV.run_triple_std_noRo 𝔸 _ _ R hU hRo =
      @Va743ddf4.RAV.run_triple_std_noUnif 𝔸 _ _ R hU :=
  ⟨rfl, rfl⟩

#check SSA.SC.Pool.LeRet.unif_infs_of_left
#check SSA.SC.Pool.LeRet.unif_infs_split

/-- Excluding the new invariant at the typing flag recovers the
earlier hereditary relation, even at inputs without a fitting start. -/
example {R : Bool → V029ee33c.Ref.CRule → Prop}
    (hRT : ¬ R false .roInvTot) (off : ∀ b, ¬ R b .fixUnif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {M : LTyR (thr 𝔸).parts Γ k}
    {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (SSA.Ref.scTotCl (thr 𝔸)).ValidLab L t M ∧
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidLab L t M := by
  have prev := V029ee33c.Ref.CDerOn.toPrevious hRT h
  have hv := (Vf103e7f4.SC.Std.CDerOn.sound_std_totCl (fun b hb => (off b hb).elim) prev).1
  exact ⟨hv, fun γ e => StartedTotal.validAt_of_legacy (hv γ e)⟩

/-- A set of the revised rules can exclude unrestricted uniformity
while admitting both invariants and the restricted uniformity rule. -/
private def rules (_ : Bool) (c : V029ee33c.Ref.CRule) : Prop := c ≠ .fixUnif

example : rules false .roInvTot ∧ rules false .roInv ∧ rules true .fixUnifN := by
  unfold rules
  decide

/-- A single derived SC rewrite gives total guarantees on both physical
schedulers. Only the right-hand region has a total typing. -/
example {R : Bool → V029ee33c.Ref.CRule → Prop}
    (off : ∀ b, ¬ R b .fixUnif)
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
  have hu : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif := fun b hb => (off b hb).elim
  have he := V029ee33c.SC.Std.CEq.sound_std hu (j := .reg L r r' P) heq
  have hv := (V029ee33c.SC.Std.CDerOn.sound_std hu ht).1
  have hr := V5f8fd950.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 he hv
  exact ⟨V933cfb5a.SC.Std.scTotCl_run_tripleTotal_std hr hPre,
    V933cfb5a.Ref.scTotCl_run_tripleTotal_ra (T := thr 𝔸) (RAV.overT 𝔸) not_blocked hr hPre⟩

end SSA.JointClient1eb1e67f
