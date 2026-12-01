module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Institution.Thms

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Proofs

open LambdaSSA (FiniteCFG)
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Elgot.ITree (HasTrace HandledTrace Replay TraceLE)
open Silmaril.Elgot.OrderedKleisli (BindMonotone BottomIteration)
open Silmaril.Logic.ITree
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery.RequestTree (Word)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
  (RequestTag)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
  renaming Trace → TaggedTrace, request → taggedRequest
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source
  (Interpretation tagged tagged_evaluate)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
  renaming Model → OrderedModel, Valid → OrderedValid, Satisfies → OrderedSatisfies,
    check_eq_true_iff_valid → ordered_check_iff_valid

variable {K L m : Nat}

theorem erase_eq_source {g : Code K m} {t : TableRTL K m} (h : admit? g = some t) :
    g.erase = t.direct.source :=
  (congrArg FiniteCFG.erase (admit_iff.mp h)).symm.trans (encode_erase t)

private theorem read_admitted (g : Code K m) (h : (admit? g).isSome) :
    admit? g = some (read g h) :=
  (Option.some_get h).symm

theorem check_iff_ordered (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔ ∀ M : OrderedModel, ∀ b,
      M.interpretation.evaluate s.left.erase b ≤ M.interpretation.evaluate s.right.erase b := by
  calc
    _ ↔ ∀ M : Model.{0,0} Source.Handled.signature.toSignature, s.Satisfies M :=
      s.check_iff_valid h
    _ ↔ ∀ M : Model.{0,0} Source.Handled.signature.toSignature,
        Source.Handled.Satisfies M (s.toSource h) :=
      forall_congr' fun M => s.satisfies_source h M
    _ ↔ OrderedValid (s.toSource h) :=
      (Source.Handled.check_iff_valid _).symm.trans (ordered_check_iff_valid _)
    _ ↔ _ := by
      simp only [OrderedValid, OrderedSatisfies, Flat.Sentence.toSource,
        erase_eq_source (read_admitted s.left h.1), erase_eq_source (read_admitted s.right h.2)]

theorem tagged_hasTrace {g : Code K m} {t : TableRTL K m} (h : admit? g = some t)
    (b : Bool) (w : Word) (r : Except RequestTag Result) :
    HasTrace (Flat.run g b) (trace w r) ↔ (r, w) ∈ (tagged.evaluate g.erase b).outcomes := by
  rw [run_eq_source h (raise_iff.mpr rfl), erase_eq_source h, tagged_evaluate]
  exact Source.runAt_hasTrace t.direct t.direct.start b w r

theorem tagged_allReplies {g : Code K m} {t : TableRTL K m} (h : admit? g = some t)
    (b : Bool) (p : FiniteTrace) :
    HandledTrace (TraceInstitution.allRepliesModel Source.Handled.signature).step ()
        (Flat.run g b) p ↔
      match observation p with
      | none => True
      | some out => out ∈ (tagged.evaluate g.erase b).outcomes := by
  have native : HandledTrace (TraceInstitution.allRepliesModel Source.Handled.signature).step ()
      (Flat.run g b) p ↔ HasTrace (Flat.run g b) p :=
    ⟨And.left, fun seen => ⟨seen, Replay.allReplies p⟩⟩
  rw [native, hasTrace_observation]
  cases observation p with
  | none => rfl
  | some out =>
    obtain ⟨r, w⟩ := out
    exact tagged_hasTrace h b w r

private theorem traceLE_iff_tagged {g : Code K m} {j : Code L m} {t : TableRTL K m} {u : TableRTL L m}
    (left : admit? g = some t) (right : admit? j = some u) (b : Bool) :
    TraceLE (Flat.run g b) (Flat.run j b) ↔
      (tagged.evaluate g.erase b).outcomes ⊆ (tagged.evaluate j.erase b).outcomes := by
  constructor
  · rintro included ⟨out, word⟩ seen
    exact (tagged_hasTrace right b word out).mp
      (included _ ((tagged_hasTrace left b word out).mpr seen))
  · intro included p seen
    have seen' : HandledTrace (TraceInstitution.allRepliesModel Source.Handled.signature).step ()
        (Flat.run g b) p := ⟨seen, Replay.allReplies p⟩
    have observed := (tagged_allReplies left b p).mp seen'
    apply ((tagged_allReplies right b p).mpr ?_).1
    cases view : observation p with
    | none => trivial
    | some out =>
      rw [view] at observed
      exact included observed

theorem check_iff_tagged (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔ ∀ b,
      (tagged.evaluate s.left.erase b).outcomes ⊆ (tagged.evaluate s.right.erase b).outcomes := by
  have left := read_admitted s.left h.1
  have right := read_admitted s.right h.2
  refine (Flat.compare_iff_valid left right).trans (forall_comm.trans (forall_congr' fun b => ?_))
  exact (TraceInstitution.valid_hasTrace_iff (S := Source.Handled.signature)
    (Flat.run s.left b) (Flat.run s.right b)).trans (traceLE_iff_tagged left right b)

theorem check_iff_requests (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔
      ∀ (F : Type → Type) [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
        [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)],
        BindMonotone (m := F) → BottomIteration (M := F) →
        ∀ (request : Bool → value Bit → F (value Answer)) b,
          (Interpretation.ofRequest request ⊥ ⊥).evaluate s.left.erase b ≤
            (Interpretation.ofRequest request ⊥ ⊥).evaluate s.right.erase b := by
  constructor
  · intro accepted F _ _ _ _ _ _ mono least request b
    let M : OrderedModel :=
      { carrier := F, bind_mono := mono, least_iteration := least,
        interpretation := .ofRequest request ⊥ ⊥ }
    exact (check_iff_ordered s h).mp accepted M b
  · intro valid
    let _ : ∀ X : Type, PartialOrder (TaggedTrace X) := Tagged.outcomeOrder Word RequestTag
    let _ : ∀ X : Type, OrderBot (TaggedTrace X) := Tagged.outcomeBot Word RequestTag
    exact (check_iff_tagged s h).mpr fun b =>
      valid TaggedTrace Tagged.outcome_bind_monotone Tagged.outcome_bottom_iteration taggedRequest b

theorem counterexample_tagged (s : Flat.Sentence) (h : s.Admitted) {w : Witness s.exits}
    (found : Flat.counterexample? s.left s.right = some w) :
    (w.observation.outcome, w.word) ∈ (tagged.evaluate s.left.erase w.input).outcomes ∧
      (w.observation.outcome, w.word) ∉ (tagged.evaluate s.right.erase w.input).outcomes := by
  obtain ⟨seen, missing⟩ := Flat.counterexample_trace found
  exact ⟨(tagged_hasTrace (read_admitted s.left h.1) _ _ _).mp seen,
    fun member => missing ((tagged_hasTrace (read_admitted s.right h.2) _ _ _).mpr member)⟩

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Proofs
