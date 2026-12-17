module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
public import Silmaril.SSA.RoundDisclosure.Chain.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Names
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Parts
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Round
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Run
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Refutation

/-! The two outside takes in this example are possible strictly before any
round result. The round never writes the cached value. -/

public section
namespace SSA.Pool.RoundDisclosure.Gate
open _root_.SSA Nom Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

/-- The mapped source is the target tree for every state. -/
theorem projected (x : Val Nat) : mapped cycle erase x = cycle PUnit.unit :=
  Proofs.projected x

/-- Full body hypotheses, including both validities with the invariant at
every backedge and pool equivalence under all admissible tests. -/
theorem square : Square parameters Set.univ (inv (Val Nat)) (inv PUnit) cycle cycle erase :=
  Proofs.square

theorem entry :
    Supports (↑reserve : Set Nat) (Tree.ret (.name 4) : Code Nat (Val Nat)) ∧
      ((.name 4 : Val Nat), holder) ∈ Machine.namesPost (inv _) reserve :=
  Proofs.entry

/-- The state carries 4 and the projection drops it. -/
theorem lost : 4 ∈ supp (Val.name 4 : Val Nat) ∧
    4 ∉ insert 0 (parameters ∪ supp (erase (.name 4)) ∪ supp holder) :=
  Proofs.lost

theorem share_names (b : Bool) : supp (share b) ⊆ parameters := Proofs.share_names b

/-- The only payload deposited by the selected thread omits 4. -/
theorem handle_names : supp handle ⊆ parameters := Proofs.handle_names

theorem payload_names (v : Val Nat) : supp (payload v) = insert 2 v.names :=
  Proofs.payload_names v

theorem start {v : Val Nat} (hv : v.names ⊆ reserve) :
    Start (observer v) reserve (table v) 0 holder none (cursor v 0) := Proofs.start hv

theorem fits (v : Val Nat) : Fits Std.Fml.sem (initial v) (share false) := Proofs.fits v

/-- Initially there is no path from the observer's part through free locks
and stopped entries to a payload containing any specified name. -/
theorem hidden (v : Val Nat) (w : Nat) : ¬ Access Std.Fml.sem w (table v) (share false) :=
  Proofs.hidden v w

/-- One private release, with no outside events. The thread is waiting
to reacquire at the cut. -/
theorem first (v : Val Nat) : ∃ D, Logged (machine Nat) Std.Fml.sem (observer v) [] [release v]
    (reserve, initial v, cursor v 0) (D, cut v, cursor v 0) :=
  Proofs.first v

theorem cut_fits (v : Val Nat) : Fits Std.Fml.sem (cut v) (share false) := Proofs.cut_fits v

theorem no_receipt (v : Val Nat) (w : Nat) : ¬ (release v).took Std.Fml.sem w :=
  Proofs.no_receipt v w

/-- The other schedule can return at the backedge. This happens when
the round takes the handle back before the outside acquires the lock. -/
theorem can_return (v : Val Nat) (D : Finset Nat) :
    ∃ D' ts σ, Logged (machine Nat) Std.Fml.sem (observer v) [] ts (D, cut v, cursor v 0)
      (D', σ, cursor v 0) ∧ σ.toTbl = table v ∧ σ.out.val 0 = some (.inr PUnit.unit, holder) :=
  Proofs.can_return v D

/-- A lock take followed by a thread take. -/
theorem chain (v : Val Nat) : Takes Std.Fml.sem (opened v) (share false) (.ent 1) (payload v) :=
  Proofs.chain v

theorem access (v : Val Nat) {w : Nat} (hw : w ∈ supp (payload v)) :
    Access Std.Fml.sem w (opened v) (share false) := Proofs.access v hw

/-- The named script actually makes both moves with no intervening
private step. The observer gets the handle, then the cached heap. -/
theorem two_moves (v : Val Nat) (D : Finset Nat) :
    ∃ D', Logged (machine Nat) Std.Fml.sem (observer v) [letter v 0, letter v 1] []
      (D, cut v, cursor v 0) (D', (cut v).withTbl ((table v).thDel 1), cursor v 2) :=
  Proofs.two_moves v D

/-- A second start can clear the secret while preserving every token. -/
theorem table_edit : Patch Std.Fml.sem 4 {.ent 1} (table (.name 4)) (table (.name 5)) :=
  Proofs.table_edit

theorem stored_iff (v : Val Nat) : Stored 4 (table v) ↔ 4 ∈ v.names :=
  Proofs.stored_iff v

/-- At every supported cache value, the original observer reaches its
last cursor exactly when that value is name 4. -/
theorem covers_iff {v : Val Nat} (hv : v.names ⊆ reserve) :
    Covers (machine Nat) Std.Fml.sem (observer (.name 4)) reserve (initial v)
      (cursor (.name 4) 0) (cursor (.name 4) 2) ↔ v = .name 4 :=
  Proofs.covers_iff hv

end SSA.Pool.RoundDisclosure.Gate

/-- Literal (E2) fails on the standard pool, even at a cut with no
earlier outside move or round result. This does not refute uniformity. -/
theorem SSA.Pool.RoundDisclosure.not_beforeResult : ¬ SSA.Pool.RoundDisclosure.BeforeResult Nat :=
  SSA.Pool.RoundDisclosure.Gate.Proofs.refutes
