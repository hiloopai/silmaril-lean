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
    (SSA.Ref.scTotCl (thr 𝔸)).ValidLab L t M := by
  have prev := V029ee33c.Ref.CDerOn.toPrevious hRT h
  exact (Vf103e7f4.SC.Std.CDerOn.sound_std_totCl (fun b hb => (off b hb).elim) prev).1

/-- A set of the revised rules can exclude unrestricted uniformity
while admitting both invariants and the restricted uniformity rule. -/
private def rules (_ : Bool) (c : V029ee33c.Ref.CRule) : Prop := c ≠ .fixUnif

example : rules false .roInvTot ∧ rules false .roInv ∧ rules true .fixUnifN := by
  unfold rules
  decide

end SSA.JointClient1eb1e67f
