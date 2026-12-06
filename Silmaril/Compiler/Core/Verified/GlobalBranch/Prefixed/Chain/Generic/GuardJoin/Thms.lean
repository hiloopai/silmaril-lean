module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGuardJoin

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics Preexec WitnessSmt RankedReplay GuardValue
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {w : Choices (a.rows.length+1)} {z : Choices (ids (preexec a l tid)).length}
  {ρ : Silmaril.Logic.Smt.Model}

/-- At a uniquely assigned reader UID, the derived leaf emission is the
ID of its ranked occurrence. Activity is not involved in the lookup. -/
theorem emitted_at (a : Ranked.Projection q slot) (u : Inputs) (r : Rank a.rows.length)
    (path : CoreAdapter.Path) (k : Nat) (hp : a.path r = (.reader,path)) (hk : u.uid path = some k)
    (unique : ∀ r' : Rank a.rows.length, (a.path r').1 = .reader → u.uid (a.path r').2 = some k → r' = r) :
    emitted a u k = some (rankId r) := emittedProof a u r path k hp hk unique

/-- An accepted local witness supplies the guard value from the scalar
payload of the selected writer, not from an asserted branch decision. -/
theorem selected_local (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    selectedRead g (g.lift w) = some (valuation a).guard := selectedLocalProof g pass

/-- Any reflected pinned choices feed the same read to the producer. In
particular the selected writer is the last prefix store (or the explicit
initializer store with no prefix), never the unspecified Create. -/
theorem selected_pinned (g : Checked a l tid) (pass : Passes (a.fixed tid) w)
    (agree : g.ActiveReadAgreement ρ z w) :
    z.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    selectedRead g z = some (valuation a).guard := selectedPinnedProof g pass agree

/-- For arbitrary accepted prefix length, the ranked mask retains both
static arms, and only the selected arm is in the active inventory. -/
theorem inventory_ids (a : Ranked.Projection q slot) (tid : Nat) :
    (inventory a tid).map Prod.fst = (a.prefixRanks ++ [a.guardRank,a.yesRank,a.noRank,a.resultRank]).map rankId ∧
    ((inventory a tid).filter Prod.snd).map Prod.fst =
      (a.prefixRanks ++ [a.guardRank,a.armRank,a.resultRank]).map rankId := inventoryProof a tid

/-- The carrier mask here is the activity of the actual checked generic
preexecution at the corresponding IDs, not just a second normalized list. -/
theorem inventory_active (g : Checked a l tid) (r : Rank a.rows.length) :
    activeB (preexec a l tid) (valuation a) (rankId r) = (a.fixed tid).active r := by
  rw [← g.inventory.rankId r, g.inventory.rankActivity r]

/-- The checked occurrence evaluator selects precisely the ranked arm.
Only signed representability is required in addition to the read join;
no local captured SMT queue is a premise of the pinned RF calculation. -/
theorem site_guard (s : {s : Site // s.literal = q.body.spine.reader.compare})
    {lo hi : Int} (h0 : lo ≤ 0) (h1 : 1 ≤ hi)
    (hz : GuardBinding.Semantics.Decision.InRange lo hi (valuation a).guard)
    (hk : GuardBinding.Semantics.Decision.InRange lo hi q.body.spine.reader.compare) :
    s.val.value lo hi (.specified (valuation a).guard) = some (Ranked.taken q.body.spine a.initValue) :=
  siteGuardProof s h0 h1 hz hk

/-- At the checked condition occurrence the accepted-witness computation
reduces to the scoped build with the exact ranked decision. This does not
presuppose a successful action-cache, taint or map replay. -/
theorem run_local (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (u : Inputs) (n : Nat)
    (s : {s : Site // s.literal = q.body.spine.reader.compare})
    (hs : checkedSite q.body.spine.readerPath q.body.spine.reader = some s)
    (h0 : l.named.observed.lo ≤ 0) (h1 : 1 ≤ l.named.observed.hi)
    (hz : GuardBinding.Semantics.Decision.InRange l.named.observed.lo l.named.observed.hi (valuation a).guard)
    (hk : GuardBinding.Semantics.Decision.InRange l.named.observed.lo l.named.observed.hi q.body.spine.reader.compare) :
    let i := inputs a u
    run g (g.lift w) u n = Producer.Scoped.build q.body.spine
      ⟨i.tables,i.globalEmit,s.val.at (Ranked.taken q.body.spine a.initValue),i.underLimit,i.pureExpand⟩ n := by
  simp [run,selected_local g pass,Producer.Scoped.buildFromRead,GuardValue.site,hs,site_guard s h0 h1 hz hk]

/-- The result of running the same occurrence producer is independent of
which satisfying pinned assignment was decoded. This equates two calls
to the producer, not their outputs to phase-distinct ranked relations. -/
theorem reflected_run (g : Checked a l tid) (h : g.script.Holds ρ) (pass : Passes (a.fixed tid) w)
    (u : Inputs) (n : Nat) :
    ∃ (hr : @WitnessSmt.InRange (ids (preexec a l tid)).length ρ),
      let z := WitnessSmt.decode ρ hr
      z.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
        selectedRead g z = some (valuation a).guard ∧ run g z u n = run g (g.lift w) u n := by
  obtain ⟨hr,_,_,_,agree,_,_,_,_⟩ := g.reflectScript h pass false
  have eq := selected_pinned g pass agree
  exact ⟨hr,eq.1,eq.2,by simp [run,eq.2,selected_local g pass]⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
