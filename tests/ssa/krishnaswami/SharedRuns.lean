module

import Silmaril.SSA.KrishnaswamiSharedRuns.Thms
import Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms

/-! Neel Krishnaswami's allocate/read/free equation at the reduced rule set.
Use the original law assembly without supplying a semantic invariant or
restricting the equation flag. -/

namespace SSA.V014e1d3a.Examples

open SSA.Ref (CRuleD16)
open SSA.Designated.SC SSA.Designated.SC.Std

example : CRuleD16.NoDet .roInv ∧ ¬ CRuleD16.NoDetRo .roInv := by decide

example : CRuleD16.NoDetRo .fixUnifN ∧ CRuleD16.NoDetRo .law ∧
    ¬ CRuleD16.NoDetRo .eqEffectReg ∧ ¬ CRuleD16.NoDetRo .eqEffectLab ∧
    ¬ CRuleD16.NoDetRo .det ∧ ¬ CRuleD16.NoDetRo .fixUnif := by decide

variable {A : Type} [DecidableEq A] [Infinite A]

-- Recover the original statement with the author's one-line inclusion.
example (b : Bool) :
    RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) :=
  (SC.Std.prog3_eq_noRo b).mono fun _ _ h => h.1

-- The three guarded premises in the original law assembly are vacuous.
-- Both endpoint validity and behavioral equality follow from the derivation.
example (b : Bool) :
    CEqRegRuns (poolEqRuns A) lty7 prog3 exit7 (Designated.Ref.obsA (thr A) [] ⊤ ∅) :=
  V4b3f8f5b.SC.Std.CEq.sound_std_order_laws (R := fun _ => CRuleD16.NoDetRo)
    (j := .reg lty7 prog3 exit7 (Designated.Ref.obsA (thr A) [] ⊤ ∅))
    (fun _ h => (h.1.2.1 rfl).elim) (fun _ h => (h.1.2.2 rfl).elim)
    (fun _ h => (h.2 rfl).elim) (SC.Std.prog3_eq_noRo b)

-- An idle frame may have names beyond D. Supply only the original
-- threadwise safety and fitting-start conditions to the reverse direction.
open Nom SepAlg SSA.Pool
open scoped ProdAlg

example {S : ActSig} {W Fml X : Type} [NomSepAlg A W] [Nominal A Fml] [Nominal A X]
    [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)]
    {M : Machine A S W} {sem : Fml → Set (Part A W Fml)} {Q : Finset A → Set (X × Part A W Fml)}
    {t : A} {D : Finset A} {k g : Part A W Fml} {c : Tree (thrSigF A Fml S).R X}
    {w : W} {τ : Tok A Fml}
    (e : M.Equivariant) (nb : ∀ a w, M.step a w ≠ some ∅)
    (safe : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (fit : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t c k none) g (w, τ))
    (domain : τ.2.2.dom ⊆ D) (known : t ∈ D)
    (stuck : StuckAt M sem (SSA.Pool.Env.still X g) D
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t c k none) PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w :=
  (SC.Pool.blocked_closed_iff_stuckAt_of_safeD e nb safe fit domain known).mpr stuck

end SSA.V014e1d3a.Examples
