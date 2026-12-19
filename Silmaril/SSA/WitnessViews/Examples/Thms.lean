module

public import Silmaril.SSA.WitnessViews.Examples.Defs
public import Silmaril.SSA.WitnessPackets.Examples
import Silmaril.Proofs.SSA.WitnessViews.Tagged
import Silmaril.Proofs.SSA.WitnessViews.Unlinked
import Silmaril.Proofs.SSA.WitnessViews.Twins

/-! # Hiding and its remaining tests on explicit inputs

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

public section

namespace SSA.WitnessViews

open Ref

/-- The released packet example uses extra owned heap for its key. It has no
reversible observation on the original input. Compare `Tagged.no_packet`. -/
theorem packet_without_view (φ : Fx) :
    let B := LTyR.arr Cycle.Loc WitnessPackets.Example.tagged φ
    WitnessPackets.Covered B ∧ ¬ Entries B :=
  ⟨⟨Cycle.Loc, WitnessPackets.packet_of_spare WitnessPackets.Example.spare⟩, Proofs.no_packet_view⟩

end SSA.WitnessViews

namespace SSA.WitnessViews.Cycle

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation

theorem admitted {x y : ℕ} (ne : x ≠ y) : heap x y ∈ edge.sat (((), y), x) :=
  Proofs.admitted ne

theorem one : OneOrbit edge :=
  Proofs.one

theorem minimal : Antichain (hidden edge) :=
  Proofs.minimal

theorem same_heap : (hidden edge).Entails (ambiguous (hidden edge)) :=
  Proofs.same_heap

theorem invisible : (visible edge).Entails .bot :=
  Proofs.invisible

theorem no_recovery : ¬ Reads (hidden edge) :=
  Proofs.no_recovery

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden edge)) :=
  Proofs.no_stage

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers edge :=
  Proofs.no_packet q

/-- Even with all four ambiguity properties the restricted domain can be empty. -/
theorem discarded : (retain edge).Entails .bot :=
  Proofs.discarded

theorem hasView : HasView edge :=
  Proofs.hasView

theorem hide {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Loc))}
    (d : EqAt L.wk t.wk u.wk edge) : EqAt L t u (hidden edge) :=
  Proofs.hide d

end SSA.WitnessViews.Cycle

namespace SSA.WitnessViews.Tagged

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc edge heap)

theorem admitted : heap 0 1 ∈ domain.sat (((), (1 : ℕ)), ((0 : ℕ), Sum.inl ())) :=
  Proofs.admitted

theorem one : OneOrbit domain :=
  Proofs.one

theorem minimal : Antichain (hidden domain) :=
  Proofs.minimal

theorem ambiguous_inputs : (hidden domain).Entails (ambiguous (hidden domain)) :=
  Proofs.ambiguous_inputs

theorem invisible : (visible domain).Entails .bot :=
  Proofs.invisible

theorem not_functional : ¬ Reads domain :=
  Proofs.not_functional

theorem unchanged : retain domain = domain :=
  Proofs.unchanged

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden domain)) :=
  Proofs.no_stage

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Arg Z) : ¬ q.Covers domain :=
  Proofs.no_packet q

theorem hasView : HasView domain :=
  Proofs.hasView

theorem hide {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Arg))}
    (d : EqAt L.wk t.wk u.wk domain) : EqAt L t u (hidden domain) :=
  Proofs.hide d

/-- For every grade the released recovery test fails both before and after hiding. -/
theorem not_recoverable (φ : Fx) :
    ¬ BaseRecordEquality.Recoverable (.arr Arg domain φ) ∧
    ¬ BaseRecordEquality.Recoverable (LTyR.arr Arg domain φ).ex :=
  Proofs.not_recoverable φ

/-- Both observations return the witness in the extended context. -/
theorem partner_premise :
    EqAt (LTyR.arr Loc .top .one).wk (view (WitnessPackets.swap domain)).wk byWitness domain ∧
    EqAt (LTyR.arr Loc .top .one).wk byWitness (view outward).wk domain :=
  Proofs.partner_premise

/-- On two-way links, observing the outward link suffices to return the partner. -/
theorem partner :
    EqAt (.arr Loc .top .one) (view (WitnessPackets.swap domain)) (view outward) (hidden domain) :=
  hide (partner_premise.1.transLab partner_premise.2)

end SSA.WitnessViews.Tagged

namespace SSA.WitnessViews.Unlinked

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc)

theorem admitted {x y : ℕ} (h : x ≠ y) : Heap.single y (.num 0) ∈ loose.sat (((), y), x) :=
  Proofs.admitted h

theorem one : OneOrbit loose :=
  Proofs.one

theorem minimal : Antichain (hidden loose) :=
  Proofs.minimal

theorem same_heap : (hidden loose).Entails (ambiguous (hidden loose)) :=
  Proofs.same_heap

theorem invisible : (visible loose).Entails .bot :=
  Proofs.invisible

theorem unchanged : remainder loose = hidden loose :=
  Proofs.unchanged

theorem retained : retain loose = loose :=
  Proofs.retained

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden loose)) :=
  Proofs.no_stage

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers loose :=
  Proofs.no_packet q

theorem no_view : ¬ HasView loose :=
  Proofs.no_view

/-- No exposed covering graph reduces this domain, even if it is nonfunctional. -/
theorem every_key {Z : sig.Ty} {Q : Assn I [Loc, Z]}
    (e : Exposes Q loose) (c : (hidden loose).Entails ((hidden Q).star .top)) :
    remainder Q = hidden loose :=
  Proofs.every_key e c

end SSA.WitnessViews.Unlinked

namespace SSA.WitnessViews.Twins

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (Loc I)

theorem admitted : pairHeap 0 1 2 ∈ pairInput.sat (((), (1 : ℕ)), (0 : ℕ)) ∧
    pairHeap 0 1 2 ∈ pairInput.sat (((), (2 : ℕ)), (0 : ℕ)) :=
  Proofs.admitted

theorem stored {x y : ℕ} {w : Heap ℕ} (p : w ∈ pairInput.sat (((), y), x)) :
    w.val y = some (.name x) :=
  Proofs.stored p

theorem fixed_witness : Reads pairInput :=
  Proofs.fixed_witness

theorem one : OneOrbit pairInput :=
  Proofs.one

theorem minimal : Antichain (hidden pairInput) :=
  Proofs.minimal

theorem ambiguous_inputs : (hidden pairInput).Entails (ambiguous (hidden pairInput)) :=
  Proofs.ambiguous_inputs

theorem invisible : (visible pairInput).Entails .bot :=
  Proofs.invisible

theorem unchanged : retain pairInput = pairInput :=
  Proofs.unchanged

theorem no_stage : ¬ EntryExchange.Staged (basis (hidden pairInput)) :=
  Proofs.no_stage

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers pairInput :=
  Proofs.no_packet q

theorem no_view : ¬ HasView pairInput :=
  Proofs.no_view

/-- No exposed covering graph reduces this domain, even if it is nonfunctional. -/
theorem every_key {Z : sig.Ty} {Q : Assn I [Loc, Z]}
    (e : Exposes Q pairInput) (c : (hidden pairInput).Entails ((hidden Q).star .top)) :
    remainder Q = hidden pairInput :=
  Proofs.every_key e c

end SSA.WitnessViews.Twins
