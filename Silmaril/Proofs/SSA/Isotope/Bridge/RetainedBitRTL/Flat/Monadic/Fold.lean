module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Fold.Defs
public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Thms

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Proofs

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Answer bit answer)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery (queryBit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
  (Plan)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
  (planStepWith actionResult)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
  (ResidualAction)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
  renaming Trace → TaggedTrace, request → taggedRequest
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
  (UnitTable)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
  renaming request → treeRequest, run → runUnit
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
  (Events runRegion_eq_run)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source
  (small_tree runAt_eq_compiled)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered
  (denote select body)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source
  (tagged compile_evaluate)

attribute [local instance] small_tree

variable {K m N : Nat}

local notation "foldTagged" => Interpret.fold (E := Events) (m := TaggedTrace) taggedHandler

private theorem fold_pure {A : Type} (a : A) : foldTagged (pure a) = pure a :=
  (Interpret.foldHom (E := Events) (m := TaggedTrace) taggedHandler).map_pure a

private theorem answer_replyBits (a : value Answer) :
    answer (replyBits a).1 (replyBits a).2 = a := by
  rcases a with (v | v) <;> rcases v with (u | u) <;> cases u <;> rfl

private theorem fold_request (op q : Bool) :
    foldTagged (treeRequest op (bit q)) = taggedRequest op (bit q) := by
  have query : queryBit (bit q) = q := by cases q <;> rfl
  rw [treeRequest, query, Interpret.fold_vis]
  simp only [taggedHandler, map_eq_pure_bind, bind_assoc, pure_bind, fold_pure, answer_replyBits,
    bind_pure]

private theorem fold_plan (p : Plan N m) :
    foldTagged (planStepWith treeRequest p) = planStepWith taggedRequest p := by
  induction p with
  | stop a => exact fold_pure _
  | ask op q lf lt rf rt ihlf ihlt ihrf ihrt =>
    simp only [planStepWith, Interpret.fold_bind, fold_request]
    apply bind_congr
    intro answer
    cases answer with
    | inl b =>
      cases b with
      | inl _ => exact ihlf
      | inr _ => exact ihlt
    | inr b =>
      cases b with
      | inl _ => exact ihrf
      | inr _ => exact ihrt

private theorem fold_unit (g : UnitTable N m) (a : ResidualAction N m) :
    foldTagged (runUnit g a) = denote taggedRequest g a := by
  unfold runUnit denote select
  cases actionResult a with
  | inl r => exact fold_pure _
  | inr i =>
    rw [Sum.elim_inr, Sum.elim_inr, Interpret.fold_iter]
    exact congrArg (fun step => iter step i) (funext fun j => fold_plan (g.row j))

theorem fold_eq_tagged {g : Code K m} {t : TableRTL K m} (h : admit? g = some t) (b : Bool) :
    Interpret.fold (E := Events) (m := TaggedTrace) (A := Result) taggedHandler (Flat.run g b) =
      tagged.evaluate g.erase b := by
  rw [run_eq_source h (raise_iff.mpr rfl), runAt_eq_compiled, runRegion_eq_run, fold_unit,
    evaluate_eq_source tagged h]
  exact (compile_evaluate tagged t.direct t.direct.start b).symm

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Proofs
