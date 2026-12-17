module

import Silmaril.SSA.KrishnaswamiClosedRuns.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Import client for Neel Krishnaswami's standard closed-run theorems at 990f4482. -/

namespace SSA.ClosedRuns.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev ty : SSA.Std.sigD16.LTy := .arr (.base .val)
private abbrev T := thr ℕ
private abbrev P := Designated.Ref.obsA T [] ⊤ ∅
private abbrev L : LTyR T.parts [] ty :=
  LTyR.arr (I := T.parts) (.base SSA.Std.SBase.val) (Designated.Ref.obsA T [.base .val] ⊤ ∅) Fx.one

-- Pair the current label with itself, select the first arm and jump with seven.
private def projected : CTm T [] .nil ty .reg :=
  .app (.fst (.pair .stoup .stoup)) (SSA.Std.numTD16 7)

private abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) : Prop :=
  c ≠ .fixUnif ∧ c ≠ .roInv

example (b : Bool) : rules b .law ∧ rules b .det := by simp [rules]

-- Krishnaswami's prog3 theorem uses a different rule selection.
example : SSA.Ref.CRuleD16.NoDet .roInv := by decide

private abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules

private theorem projection (b : Bool) : Der (.eqReg b L projected exit7 P) := by
  have t : Der (.lab .part L (CTm.stoup (ξ := .nil)) L) := .stoup (by decide) .part
  have eq : Der (.eqLab b L (.fst (.pair (.stoup (ξ := .nil)) .stoup)) .stoup L) :=
    .andBeta1 (by simp [rules]) (.fst (by decide) .part (.pair (by decide) .part t t)) t
  exact RunOrder.Ref.CDerOn.congApp (by simp [rules]) eq (SSA.Std.numTD16 7)

example : (SSA.Std.statePart (emp : Heap ℕ), Obs.obs ⊤ ∅) ∈ P.sat () := ⟨rfl, rfl⟩

-- Both law and det are enabled. Their premises are discharged. The two
-- remaining checks only ask about rules outside this selection.
example (b : Bool) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model ℕ).Mt T.sem (regTy L P) ∅
      (regFill projected) (regFill exit7) :=
  V4b3f8f5b.SC.Std.CEq.ctxEqR_std_order_laws (R := rules)
    (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder)
    (fun _ h => (h.1 rfl).elim) (fun _ h => (h.2 rfl).elim) (projection b)

end
end SSA.ClosedRuns.Example

-- Keep the independent unconditional theorem outside the author header.
assert_not_exists SSA.StandardClosedRuns.region

open Lean in
run_cmd do
  let env ← getEnv
  let api := `SSA.V4b3f8f5b
  let mod := `Silmaril.SSA.KrishnaswamiClosedRuns
  let check (name owner : Name) : Elab.Command.CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == owner do throwError "Unexpected owner of {name}"
  for n in [`CEq.ctxEqR_std_order, `prog3_ctxEqR_order, `CEq.ctxEqR_std_order_laws,
      `prog3_ctxEqR_order_laws] do
    let name := api ++ `SC.Std ++ n
    check name (mod ++ `Std.EqPoolHolesRuns.Thms)
    let some decl := env.find? name | throwError "Missing {name}"
    for dep in [`SC.Pool.Fill.CtxEqRuns, `Ref.SafeRel.RoInvAtR] do
      unless decl.getUsedConstantsAsSet.contains (api ++ dep) do
        throwError "{name} must refer to {api ++ dep}"
  check (api ++ `SC.Std.satOrder_std_laws) `Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms
  check (api ++ `SC.Std.CEq.sound_std_order) `Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundRunsOrder.Thms
  check (api ++ `SC.Std.detSoundOrder) (mod ++ `Std.DetOrder.Thms)
  check (api ++ `SC.Std.CEq.sound_std_order_laws_ofConv) (mod ++ `Std.SoundRunsOrderLaws.Thms)
  check (api ++ `SC.CEffRegR.acquire1) (mod ++ `Conc.EffOrderGen.Thms)
  check (api ++ `SC.Pool.HoledRuns) (mod ++ `Thread.PoolHolesRuns.Defs)
  check (api ++ `SC.Pool.Fill.CtxEqRuns) (mod ++ `Thread.PoolAdequacyR.Defs)
  check (api ++ `SC.CEqRegRuns.ctxEqRuns) (mod ++ `Conc.EqPoolHolesRuns.Thms)
