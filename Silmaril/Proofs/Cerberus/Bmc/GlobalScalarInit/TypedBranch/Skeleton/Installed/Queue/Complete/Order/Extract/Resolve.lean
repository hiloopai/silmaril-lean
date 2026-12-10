module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Terms
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Reduction

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable (s : Bodies)

/-- Only syntax reduces here. In particular eco has to restore the
distinguished RF binder to the correct pivot in both compositions. -/
theorem tids_at : ∀ i, atF s tids i.val = some (tidT s i) := by
  apply allRanks
  intro a
  cases a <;> resolve_refl

theorem roles_at : ∀ i, atF s roles i.val = some (kindT s i) := by
  apply allRanks
  intro a
  cases a <;> resolve_refl

theorem diag_at : ∀ i, atF s diagonals i.val = some (diagT s i) := by
  apply allRanks
  intro a
  cases a <;> resolve_refl

theorem sign_at : ∀ i, atF s coherence (25 + i.val) = some (signT s i) := by
  apply allRanks
  intro a
  cases a <;> resolve_refl

theorem tie_at : ∀ i j, writer i = true → writer j = true →
    atF s coherence ((pairs writers writers).idxOf (symbol i,symbol j)) = some (tieT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> intro hi hj <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) | resolve_refl

theorem sb_at : ∀ i j, atF s sequenced (pos i j) = some (sbT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem mo_at : ∀ i j, atF s modification (groupedPos (pairs writers writers) i j) =
    some (moT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem fr_at : ∀ i j, atF s fromRead (groupedPos (pairs readers events.reverse) i j) =
    some (frT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem hb_at : ∀ i j, atF s happensBefore (pos i j) = some (hbT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem eco_at : ∀ i j, atF s eco (pos i j) = some (ecoT s i j) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

/-- Resolve the complete overloaded terms, keeping the very payload
subterm chosen by the unique typing. No assertion truth is used. -/
theorem rf_at : ∀ i, reader i = true →
    ∃ r ∈ inverse, ∃ v, resolve s.table r.2 = some (rfRoot s i v) := by
  apply allRanks
  intro a
  cases a <;> intro h <;> try exact absurd h (by decide)
  · refine ⟨(424,wellFormed e3 (pointer e3)),.head _,
      payloadPart (resolve s.table (wellFormed e3 (pointer e3))),?_⟩
    resolve_refl
  · refine ⟨(425,wellFormed e6 (pointer e6)),.tail _ (.head _),
      payloadPart (resolve s.table (wellFormed e6 (pointer e6))),?_⟩
    resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
