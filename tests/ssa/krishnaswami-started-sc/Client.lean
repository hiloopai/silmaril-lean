module

import Silmaril.SSA.KrishnaswamiStartedSC.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms

/-!
[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
Silmaril clients of his guarded joint soundness theorem. The closed
programs and the equation between them are from `SC/Std/EqExample`.
The total exit typing adapts the earlier Silmaril total-mode client.
-/

namespace SSA.StartedSCClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

noncomputable section

/-- Obtain safety on the shared carrier without changing the caller's rule set. -/
theorem standardSafety {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
    {R : Bool → SSA.Ref.CRuleD16 → Prop} (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) :
    V933cfb5a.Ref.CJudg.Safe j :=
  (V933cfb5a.Ref.CJudg.Sem.valid (V933cfb5a.SC.Std.CDerOn.sound_std hU h)).1

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif
private abbrev input := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev derives :=
  Va743ddf4.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) rules

private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => (h rfl).elim

/-- Law, determinism, both effect transfers and restricted uniformity remain enabled. -/
theorem enabled (b : Bool) :
    rules b .law ∧ rules b .det ∧ rules b .eqEffectReg ∧ rules b .eqEffectLab ∧ rules b .fixUnifN := by
  unfold rules
  decide

/-- Select the guarded total interpretation while retaining the old one on the same carrier. -/
theorem label :
    (V5f8fd950.Ref.scTotCl (thr ℕ)).ValidLab lty7 (.stoup (ξ := .nil)) lty7 ∧
    (SSA.Ref.scTotCl (thr ℕ)).ValidLab lty7 (.stoup (ξ := .nil)) lty7 := by
  have h : derives (.lab .tot lty7 (.stoup (ξ := .nil)) lty7) := .stoup (by decide) .tot
  exact ⟨(V933cfb5a.SC.Std.CDerOn.sound_std uniform h).1, (TotalMode.SC.sound_std uniform h).1⟩

/-- The partial typing is still interpreted by runs. -/
theorem partialExit : (scRuns (thr ℕ)).ValidReg lty7 exit7 input :=
  (V933cfb5a.SC.Std.CDerOn.sound_std uniform
    ((Va743ddf4.SC.Std.exit7_der (𝔸 := ℕ)).mono fun _ _ h => h.1.2.2)).1

private theorem seven : derives (.reg .tot lty7 exit7 input Fx.one) := by
  unfold lty7 exit7 post7
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- Total validity can be read off directly or obtained from the level theorem. -/
theorem totalExit : (V5f8fd950.Ref.scTotCl (thr ℕ)).ValidReg lty7 exit7 input :=
  (V933cfb5a.Ref.CJudg.SemLvl.sem (TotalMode.SC.sound_std_lvl uniform seven)).1

/-- The initial heap is admitted. The equation flag may be either Boolean. -/
theorem allocateReadFree (b : Bool) :
    (model ℕ).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget))
      {emp} (Machine.plus (exitPostT post7)) := by
  have he : derives (.eqReg b lty7 prog3 exit7 input) :=
    (Va743ddf4.SC.Std.prog3_eq b).mono fun _ _ h => h.2.2
  exact V933cfb5a.SC.Std.CDerOn.run_tripleTotal_below_std uniform he seven
    (by rintro _ rfl; exact ⟨rfl, rfl⟩)

end
end SSA.StartedSCClient
