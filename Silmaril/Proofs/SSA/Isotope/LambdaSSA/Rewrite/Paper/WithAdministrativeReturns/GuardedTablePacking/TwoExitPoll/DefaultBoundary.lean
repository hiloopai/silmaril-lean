module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DefaultBoundary.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.RequestTree.Replay.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.PairSequencing.Soundness

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary

open Silmaril.Isotope.LambdaSSA
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (drop_weakening)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

private abbrev Γ : VCtx (Ty Empty) := [Bit, Bit]

private def exitRequest : Region signature.Instr :=
  .case (.op (.ask true) (.var 0)) (.br 1 (.var 0)) (.br 2 (.var 0))

private theorem exitRequest_typed (Γ : VCtx (Ty Empty)) :
    ValueBranches (Bit :: Γ) exitRequest Labels :=
  .case (.op (.var (i := 0) rfl))
    (.br (ℓ := 1) rfl (.var (i := 0) rfl)) (.br (ℓ := 2) rfl (.var (i := 0) rfl))

private theorem repeat_typed (Γ : VCtx (Ty Empty)) :
    ValueBranches (Bit :: Γ) (.br 0 (.var 0) : Region signature.Instr) Labels :=
  .br (ℓ := 0) rfl (.var (i := 0) rfl)

/-- Default binder beta removes the two aliases while leaving the
marked call operand in place. -/
theorem aliases_replay_proof :
    Paper.Eqv [Bit] withAlias.written withKnown.written Exits := by
  refine .cfg registers (.refl entry_typed.hasType) (fun _ => ?_)
  let tail : Region signature.Instr :=
    .case (.op (.ask false) (.case (.inl (.var 0)) (.var 0) (.var 3)))
      (.let₁ .unit (exitRequest.renameVars Nat.succ)) (.br 0 (.var 0))
  have weakened (Ξ : VCtx (Ty Empty)) :=
    (exitRequest_typed Ξ).renameVars (Ren.wk (Bit :: Ξ) Ty.unit)
  have ht : ValueBranches (Bit :: Γ) tail Labels :=
    .case (.op (.case (B := Bit) (.inl (.var (i := 0) rfl))
      (.var (i := 0) rfl) (.var (i := 3) rfl)))
      (.let₁ .unit (weakened (Bit :: Γ))) (repeat_typed (Bit :: Γ))
  have beta : Paper.Eqv Γ (withAlias.body.region id)
      (tail.substVars (Tm.singleSubst (.var 0))) Labels :=
    .cfgEta (.native (.letValue (.var (i := 0) rfl) ht.hasType))
  refine beta.trans ?_
  change Paper.Eqv Γ
    (.case (.op (.ask false) (.case (.inl (.var 0)) (.var 0) (.var 2)))
      (.let₁ .unit (exitRequest.renameVars Nat.succ)) (.br 0 (.var 0)))
    (.case (.op (.ask false) (.case (.inl (.var 0)) (.var 0) (.var 2)))
      exitRequest (.br 0 (.var 0))) Labels
  refine .case (.op (.case (B := Bit) (.inl (.var (i := 0) rfl))
      (.var (i := 0) rfl) (.var (i := 2) rfl))) ?_ (.refl (repeat_typed Γ).hasType)
  simpa only [drop_weakening] using
    (Paper.Eqv.cfgEta (.native (.letValue .unit (weakened Γ).hasType)))

/-- The exact non-default conversion is one constructor-beta step,
at the first request site in the row. -/
theorem row_step_proof :
    WithConstructorCaseOperands.Step [Bit, Bit] (withKnown.body.region id) (direct.body.region id) Labels := by
  let op : signature.Instr := .ask false
  have beta : WithConstructorCaseOperands.OperandBeta (Φ := signature.Instr) Γ
      (.case (.inl (.var 0)) (.var 0) (.var 2)) (.var 0) Bit :=
    .left (A := Bit) (B := Bit) (.var (i := 0) rfl) (.var (i := 0) rfl) (.var (i := 2) rfl)
  exact WithConstructorCaseOperands.Step.caseCall op beta rfl (exitRequest_typed Γ) (repeat_typed Γ)

open _root_.Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.Observer
  (Env EnvTy cfgRun cfgRun_local cfgRun_fault cfgRun_out)
open _root_.Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.PairSequencing.Observer
  (TermObservation evalRegionWith paper_same extension_same unary_fusion_same)
open scoped Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.Observer.CanonicalUnit

/-- Mark term cases and otherwise give the first call a left reply and the
second a right reply. This observer is used only for derivability. -/
private def observation : TermObservation (α := Empty) signature.Instr where
  caseTerm := true
  evaluateCallOperand := true
  callResult
    | .ask false => some (.inl (.inr .unit))
    | .ask true => some (.inr (.inl .unit))
  callResult_typed p _ _ h := by
    cases p with
    | ask label =>
      cases label <;> cases Option.some.inj h
      · exact .inl (.inr .unit)
      · exact .inr (.inl .unit)

private def input : Env := fun _ => .inl .unit

private theorem input_typed : EnvTy [Bit] input := by
  intro i A h
  cases i with
  | zero => cases Option.some.inj h; exact .inl .unit
  | succ i => simp [At] at h

private theorem known_fault :
    evalRegionWith observation withKnown.written input = .fault := by
  let row := fun (_ : Fin 1) v =>
    evalRegionWith observation (withKnown.body.region id) (Semantics.extend input v)
  change cfgRun 1 row (.jump 0 (.inl .unit)) false = .fault
  rw [cfgRun_local _ _ (by decide)]
  have fault : row 0 (.inl .unit) = .fault := rfl
  rw [fault, cfgRun_fault]

private theorem direct_exit :
    evalRegionWith observation direct.written input = .jump 1 (.inl .unit) := by
  let row := fun (_ : Fin 1) v =>
    evalRegionWith observation (direct.body.region id) (Semantics.extend input v)
  change cfgRun 1 row (.jump 0 (.inl .unit)) false = .jump 1 (.inl .unit)
  rw [cfgRun_local _ _ (by decide)]
  have reached : row 0 (.inl .unit) = .jump 2 (.inl .unit) := rfl
  rw [reached, cfgRun_out _ _ (by decide)]

theorem known_ne_default_proof : ¬ Paper.Eqv [Bit] withKnown.written direct.written Exits := by
  intro h
  have eq := paper_same (observation := observation) h input input_typed
  rw [known_fault, direct_exit] at eq
  cases eq

theorem known_ne_unary_proof :
    ¬ Paper.Extension.Eqv (Paper.UnaryReturn.Step (Φ := signature.Instr)) [Bit]
      withKnown.written direct.written Exits := by
  intro h
  have eq := extension_same (observation := observation) (unary_fusion_same rfl) h input input_typed
  rw [known_fault, direct_exit] at eq
  cases eq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary
