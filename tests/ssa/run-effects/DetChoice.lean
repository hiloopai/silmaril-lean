module

import Silmaril.SSA.RunEffects.DetChoice.Thms
import Silmaril.SSA.RunEffectInvariant.Thms

/-!
Neel Krishnaswami's *ssa-v2*, invariant safety §7.3 (G1).
The upper program forks, hands a cell to the child, joins and
returns. It has the total triple at the wide post. Its read-only
total typing at that post is not derivable in the frozen calculus.
-/

namespace SSA.RunEffects.DetChoice.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std TotalInvariant

example {A : Type} [DecidableEq A] [Infinite A] :
    SSA.SC.DetSeq (thr A) ∧ SSA.SC.DetLoop (thr A) ∧ (poolEqRuns A).DetSoundOrder :=
  ⟨DetSeq.standard, DetLoop.standard, DetChoice.standard⟩

example : Judgment.NoAutonomousDivergence parallel pre :=
  no_div receiver.1

-- Any absorbed region is equal at the wide post, without its own
-- totality, determinacy or nonblocking promise.
private theorem forkJoin (r : CTm T Γ (Comp.all Γ) K .reg) :
    CEqRegRuns (poolEqRuns ℕ) post (CTm.choice r parallel) parallel pre ↔
      CEqRegRuns (poolEqRuns ℕ) post r parallel pre :=
  choice_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    receiver.1 (Reserved.CEffReg.author_iff.mp receiver.2) trivial

-- The two serial returns and the fork/join are different programs.
example : CEqRegRuns (poolEqRuns ℕ) post (CTm.choice serial parallel) parallel pre :=
  (forkJoin serial).mpr (PoolRelRuns.Reg.symm (Judgment.standard equation))

-- The original standard induction can enable deterministic choice
-- and both effect transfers without a per-application test.
example {A : Type} [DecidableEq A] [Infinite A] {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (law : ∀ b, ¬ R b .law) (unif : ∀ b, ¬ R b .fixUnif) (ro : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr A) (eff A)} (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.SemOrder fun _ => poolEqRuns A :=
  soundOrder (fun b e => (law b e).elim) (fun b e => (unif b e).elim)
    (fun b e => (ro b e).elim) h

end SSA.RunEffects.DetChoice.Client
