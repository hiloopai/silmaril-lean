module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Evaluation

/-! # Ordered monadic evaluation of the admitted flat endpoint

Evaluation uses the actual erased flat CFG, with its written start and exact
ordered outward tag and Bit. Soundness allows any compatible erased
interpretation in a pointed ordered Elgot monad with monotone bind and the
finite-bottom-unfolding law. A single concrete tagged observer suffices for
reflection. It admits all four replies at each opcode and query, logs each
exchange, and gives a pending request its own incomplete outcome.
-/

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic

open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Elgot.ITree (HasTrace HandledTrace)
open Silmaril.Elgot.OrderedKleisli (BindMonotone BottomIteration)
open Silmaril.Logic.ITree
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery.RequestTree (Word)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending (RequestTag)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source (Interpretation tagged)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
  renaming Model → OrderedModel

universe v
variable {K m : Nat}

/-- The direct readback preserves the literal region, including the start and
all outward positions. This equality needs no order or handler coverage. -/
theorem evaluate_eq_source {F : Type → Type v} [Monad F] [Iterate F]
    (I : Interpretation F) {g : Code K m} {t : TableRTL K m} (h : admit? g = some t) (b : Bool) :
    I.evaluate g.erase b = I.evaluate t.direct.source b :=
  congrArg (fun r => I.evaluate r b) (Proofs.erase_eq_source h)

/-- In the existing ordered-Kleisli class, validity of native erased-flat
evaluation at both inputs is exactly the checked flat verdict. -/
theorem check_iff_ordered (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔ ∀ M : OrderedModel, ∀ b,
      M.interpretation.evaluate s.left.erase b ≤ M.interpretation.evaluate s.right.erase b :=
  Proofs.check_iff_ordered s h

/-- The exact word and its pending or returning endpoint are observed in the
concrete tagged monad precisely when the native flat tree has that trace. -/
theorem tagged_hasTrace {g : Code K m} {t : TableRTL K m} (h : admit? g = some t)
    (b : Bool) (w : Word) (r : Except RequestTag Result) :
    HasTrace (Flat.run g b) (trace w r) ↔ (r, w) ∈ (tagged.evaluate g.erase b).outcomes :=
  Proofs.tagged_hasTrace h b w r

/-- Exact observation correspondence with the relational all-replies model.
The weak-tree normalization handles the empty prefix and exchange prefixes
as well as pending requests and ordered returns. -/
theorem tagged_allReplies {g : Code K m} {t : TableRTL K m} (h : admit? g = some t)
    (b : Bool) (p : FiniteTrace) :
    HandledTrace (TraceInstitution.allRepliesModel Source.Handled.signature).step ()
        (Flat.run g b) p ↔
      match observation p with
      | none => True
      | some out => out ∈ (tagged.evaluate g.erase b).outcomes :=
  Proofs.tagged_allReplies h b p

/-- The single concrete observer reflects the verdict through its existing
outcome inclusion order. -/
theorem check_iff_tagged (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔ ∀ b,
      (tagged.evaluate s.left.erase b).outcomes ⊆ (tagged.evaluate s.right.erase b).outcomes :=
  Proofs.check_iff_tagged s h

/-- The checker also decides uniform validity in the class of canonical
erased typed requests with bottom fallbacks. Forward transfer applies to
each request interpretation. Reflection uses the single tagged observer. -/
theorem check_iff_requests (s : Flat.Sentence) (h : s.Admitted) :
    s.check = some true ↔
      ∀ (F : Type → Type) [Monad F] [LawfulMonad F] [Iterate F] [LawfulElgotMonad F]
        [∀ X : Type, PartialOrder (F X)] [∀ X : Type, OrderBot (F X)],
        BindMonotone (m := F) → BottomIteration (M := F) →
        ∀ (request : Bool → value Bit → F (value Answer)) b,
          (Interpretation.ofRequest request ⊥ ⊥).evaluate s.left.erase b ≤
            (Interpretation.ofRequest request ⊥ ⊥).evaluate s.right.erase b :=
  Proofs.check_iff_requests s h

theorem counterexample_tagged (s : Flat.Sentence) (h : s.Admitted) {w : Witness s.exits}
    (found : Flat.counterexample? s.left s.right = some w) :
    (w.observation.outcome, w.word) ∈ (tagged.evaluate s.left.erase w.input).outcomes ∧
      (w.observation.outcome, w.word) ∉ (tagged.evaluate s.right.erase w.input).outcomes :=
  Proofs.counterexample_tagged s h found

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic
