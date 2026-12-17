module

public import Silmaril.SSA.RunEffectSound.Contexts.Thms
public import Silmaril.SSA.RunEffectSound.Migration.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Thms

/-! All four standard heap judgments of Neel Krishnaswami's revised SC
calculus at the run interpretation of invariant safety §7.1. -/

public section

namespace SSA.RunEffects.Judgment

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {j : CJudg (thr A) (eff A)}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- All published rules can be enabled, including both effect transfers,
deterministic choice, unrestricted uniformity, and the revised thread laws. -/
theorem standard
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) : Meaning j :=
  of_segment_sem SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    (RunOrder.SC.Std.sound_runs _ d)

theorem standard_all (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) j) : Meaning j :=
  standard d.toOn

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {N : LTyR (thr A).parts Γ k}
  {r r' : CTm (thr A) Γ ξ l .reg} {t t' : CTm (thr A) Γ ξ l (.lab k)}
  {P : CAssn (thr A) Γ} {b : Bool}

/-- The two endpoints of a derived region equation have the same
partial run typings even at a different output stoup. -/
theorem standard_reg_iff (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg b L r r' P))
    (H : LTyR (thr A).parts Γ l) (δ : Fx) :
    Reserved.Reg .part H r P δ ↔ Reserved.Reg .part H r' P δ :=
  reg_iff Heap.w1 (standard d)

/-- The effect promised by a derived label equation can vary by entry. -/
theorem standard_lab_iff (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab b L t t' N))
    (H : LTyR (thr A).parts Γ l) :
    Reserved.Lab .part H t N ↔ Reserved.Lab .part H t' N :=
  lab_iff Heap.w1 (standard d)

end SSA.RunEffects.Judgment
