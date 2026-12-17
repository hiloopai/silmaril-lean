module

import Silmaril.SSA.KrishnaswamiDetRuns.Thms
import Silmaril.SSA.RunEffects.StandardExamples.Thms

/-!
# Apply Neel Krishnaswami's revised soundness to a loop and a stoup-let

Reuse the historical derivation, including equation-to-effect transfer.
Both the operational judgment and the syntax keep their earlier identities.
Silmaril clients for ssa-v2 at `4b3f8f5b`. See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.DetRunsClient

open Nom SepAlg Designated Designated.Ref Designated.SC.Std RunEffects.StandardExamples
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev out : LTyR T.parts [] k := .arr .unit .top Fx.one
private abbrev entry : CTm T [] .nil k (.lab k) := .stoup
private abbrev ret : CTm T [] .nil k .reg := .app .stoup .unit
private abbrev pre : CAssn T [] := Assn.top.subst .unit
private abbrev program : CTm T [] .nil k .reg := .slet (exitLoop entry) ret
private abbrev typed : CJudg T (eff ℕ) := .reg .part out program pre Fx.one

private theorem loopDer : Der typed := by
  have label : Der (.lab .part out entry out) := .stoup (by simp [rules]) .part
  have weak : Der (.reg .part out ret pre Fx.none) :=
    .app (by simp [rules]) .part label .unit (Fx.le_none _)
  have strong : Der (.reg .part out (.slet entry ret) pre Fx.one) :=
    .sletReg (by simp [rules]) .part label (.app (by simp [rules]) .part label .unit (Fx.le_refl _))
  exact transfer label weak strong

-- Both inner effect rules and named uniformity are available.
private theorem sound : V4b3f8f5b.Ref.CJudg.ValidOrder typed :=
  V4b3f8f5b.SC.Std.CDerOn.soundOrder_std (by simp [rules]) (by simp [rules])
    (by simp [rules]) (by simp [rules]) loopDer

-- On the shared type, field notation still means the single-witness interpretation.
example : typed.ValidOrder := V4b3f8f5b.SC.Std.validOrder_iff_single.1 sound

-- Direct typing also covers the loop, with just the read-only invariance exclusion.
example : V4b3f8f5b.SC.CEffRegR out program pre Fx.one :=
  V4b3f8f5b.SC.Std.CDerOn.reg_effR_eq_std (by simp [rules]) loopDer

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- The empty part has a fitting start. Extract the new determinacy certificate there.
example : Pool.HasStart (model ℕ).sig ((model ℕ).lab k) T.sem ∅ emp ∧
    V4b3f8f5b.SC.Pool.DetR (model ℕ).Mt T.sem ∅ (program.den .unit) emp := by
  constructor
  · refine ⟨.still _ emp, inferInstance, {0}, .unit, 0, ⟨FMap.empty, FMap.empty⟩, none,
      Finset.empty_subset _, Pool.start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
    exact ⟨_, Pool.fitsAt_closed (w := emp) (join_emp emp)⟩
  · exact (sound.2 .det trivial .unit (emp, .none) trivial ∅
      (by simp [SSA.Std.supp_punit]) (by simp [supp_emp])).2

-- RA supplies the typing safety. Refinement and named uniformity come from SC pool equality.
example : typed.RSafe (RAV.overT ℕ) :=
  V4b3f8f5b.Ref.CDerOn.rsafe_ty_order (RAV.overT ℕ) (fun _ => poolEqRuns ℕ)
    specs_valid (eff_actValid ℕ) not_blocked
    (by simp [rules]) (fun _ => SSA.SC.EqSemRuns.pool_inOrder
      SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
    (by simp [rules]) (by simp [rules]) (fun _ _ => SSA.SC.EqSemRuns.pool_unifN
      T SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
    (by simp [rules]) (j := typed) trivial loopDer

-- The predicate selected by dot notation is the historical one.
example (b : Bool) :
    (poolEqRuns ℕ).SatOrder (eff ℕ) (ax ℕ) b ↔
      SSA.SC.EqSemRuns.SatOrder (poolEqRuns ℕ) (eff ℕ) (ax ℕ) b := Iff.rfl

-- Assemble the revised predicate instead. The total return premise is already a theorem.
example (fork : V4b3f8f5b.Ref.PoolForkLawsRuns T (eff ℕ))
    (trees : SSA.Ref.PoolRoLawsTrees T) (inner : SSA.Ref.PoolInnerLawsRuns T (ax ℕ))
    (b : Bool) : V4b3f8f5b.SC.EqSemRuns.SatOrder (poolEqRuns ℕ) (eff ℕ) (ax ℕ) b :=
  V4b3f8f5b.Ref.satOrder_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 fork (V4b3f8f5b.Ref.poolRoLawsOrder V4b3f8f5b.SC.Std.roEndsTot_std trees)
    inner b

end

end SSA.DetRunsClient
