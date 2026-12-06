module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.RankedReplay
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core Core.Dynamics Core.MemoryTrace.IntSlot Mem.Concrete

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)} {w : Choices (n+1)}
  {file : Program} {labels : Labels} {id addr : Int} {a b : Cursor} {m : Mem.Concrete.State}

theorem Carrier.activeProjection : (Carrier.rows x).Pairwise (· < ·) ∧
    ∀ i, i ∈ Carrier.rows x ↔ i ≠ 0 ∧ x.active i = true := activeProjectionProof

theorem Carrier.prefix_eq_of_split {r : Rank n} {pre post : List (Rank n)}
    (split : Carrier.rows x = pre ++ r :: post) : Carrier.prefix x r = pre :=
  prefixIdentityProof split

theorem Linked.initialValue (l : Linked c x) : l.writeValue 0 = c.initial := by
  have store : (x.kind 0).isWrite = true := by rw [l.role]; rfl
  exact (l.writeOperand l.initialActive store).2

theorem Carrier.finalValue_eq_payload (xs : List (Rank n)) :
    finalValue c.initial (xs.map c.op) = c.payload (c.source xs) := final_payload xs

/-- The ranked prefix has a latest writer independently of model acceptance. -/
theorem Linked.prefixSource (l : Linked c x) (r : Rank n) (nonzero : r ≠ 0) :
    Cat.RC11.LatestWrite (x.env w) r (c.source (Carrier.prefix x r)) :=
  filteredLatestProof l r nonzero

/-- At any linked read, the accepted selector identifies the last active
write of the prefix and the specified model value is the Raw prefix value. -/
theorem Linked.readAt (l : Linked c x) (pass : Passes x w) (pre post : List (Rank n)) (r : Rank n)
    (split : Carrier.rows x = pre ++ r :: post) (read : c.op r = .read) :
    w.rf r = c.source pre ∧ x.value.readSpecified r = true ∧
    l.readValue r = finalValue c.initial (pre.map c.op) :=
  readAtProof l pass pre post r split read

/-- The terminal source, including the initializer when no ordinary write
is active, is the greatest active write rank of the carrier. -/
theorem Linked.terminalSource (l : Linked c x) :
    let j := c.source (Carrier.rows x)
    x.active j = true ∧ (x.kind j).isWrite = true ∧
      ∀ i, x.active i = true → (x.kind i).isWrite = true → i ≤ j := terminalSourceProof l

theorem Linked.observations (l : Linked c x) (pass : Passes x w) :
    readValues c.initial (c.ops x) = l.reads.map Prod.snd := observationsProof l pass

/-- The accepted model's reads, in active rank order, are realized by one Raw
trace. The concrete ending slot holds the latest active write's linked value. -/
theorem Linked.agreement (l : Linked c x) (pass : Passes x w)
    (p : SegmentPlan c file labels id addr a (Carrier.rows x) b)
    (h : InitializedInt.Holds m id addr c.initial) :
    ∃ m', Replay file labels id addr (a.at m) c.initial (c.ops x) (l.reads.map Prod.snd)
        (b.at m') (l.writeValue (c.source (Carrier.rows x))) ∧
      Core.MemoryTrace.Run file labels (a.at m) ((c.ops x).map Op.label) (b.at m') ∧
      InitializedInt.Holds m' id addr (l.writeValue (c.source (Carrier.rows x))) :=
  agreementProof l pass p h

/-- The existing local witness SMT reflection supplies acceptance for the
same decoded selectors/clocks. No upstream SMT parity is required. -/
theorem Linked.agreement_of_script (l : Linked c x) {ρ : Silmaril.Logic.Smt.Model}
    (ok : (script x).Holds ρ) (p : SegmentPlan c file labels id addr a (Carrier.rows x) b)
    (h : InitializedInt.Holds m id addr c.initial) :
    ∃ m', Replay file labels id addr (a.at m) c.initial (c.ops x) (l.reads.map Prod.snd)
        (b.at m') (l.writeValue (c.source (Carrier.rows x))) ∧
      Core.MemoryTrace.Run file labels (a.at m) ((c.ops x).map Op.label) (b.at m') ∧
      InitializedInt.Holds m' id addr (l.writeValue (c.source (Carrier.rows x))) :=
  (decode_of_holds ok).elim (fun _ ⟨_,pass⟩ => l.agreement pass p h)

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
