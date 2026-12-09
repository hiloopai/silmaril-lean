module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

/-- A prefix trace is a trace in the combined no-fork step relation. -/
theorem prefix_steps_to_suffix {n : Nat} {e last : Source.Expr} {s s' : Sparse.State}
    (run : Source.Steps PrefixHead n e s last s') :
    Concurrent.LocalSteps SuffixStep n (asThread e) s (asThread last) s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.prefix_steps_to_suffix run

/-- The concrete EndCall fragment embeds into the combined relation,
including the pure let at its continuation. -/
theorem step_to_suffix {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : Step s e next s') : SuffixStep s e next s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.step_to_suffix step

/-- At the literal exit, the combined primitive relation has exactly the
protected call-exit steps of `Example18.Step`. -/
theorem suffix_step_exit_iff {s s' : Sparse.State} {call : CallId} {next : Thread} :
    SuffixStep s (exit call) next s' ↔ Step s (exit call) next s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.suffix_step_exit_iff

/-- The physical close preserves the heap and counters and removes only the
selected live call ID after applying the snapshot's block patches. -/
theorem exit_effect {s next : Sparse.State} {c : CallId} {out : Thread}
    (actual : SuffixStep s (exit c) out next) :
    out = .inl afterExit ∧ next.heap = s.heap ∧ next.nextTag = s.nextTag ∧
      next.nextCall = s.nextCall ∧ next.calls = s.calls.filter (· != c) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close.exit_effect (suffix_step_exit_iff.mp actual)

/-- A covering fold that preserves the explicit block map characterizes the
block component of every actual close, regardless of the enumerated plan. -/
theorem exit_preserves_blocks {s next : Sparse.State} {c : CallId} {out : Thread} {plan : ProtectorEnd.EndPlan}
    (cover : plan.Covers s.blocks c)
    (stable : ProtectorEnd.accessAll s.blocks s.calls c plan = some s.blocks)
    (actual : SuffixStep s (exit c) out next) :
    next.blocks = s.blocks :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close.exit_preserves_blocks cover stable (suffix_step_exit_iff.mp actual)

/-- In a block-preserving close, physical WF follows by weakening protector
liveness along the actual removal. This uses stability of the explicit block map. -/
theorem exit_preserves_stable_wf {s next : Sparse.State} {c : CallId} {out : Thread}
    (wf : Source.StateWF s) (actual : SuffixStep s (exit c) out next)
    (sameBlocks : next.blocks = s.blocks) : Source.StateWF next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close.exit_preserves_stable_wf wf (suffix_step_exit_iff.mp actual) sameBlocks

/-- Every target step of the literal post-g suffix has a source match. The
source uses three steps for the target free and one each for the pending free
let, the protector exit, and the final let. Both sides return the empty value
with the related final state and public scalar. -/
theorem post_g_suffix {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc localLoc : Location} {via localTag : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (cleanup : LocalCleanup target source loc localLoc localTag)
    (targetZero : target.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    SuffixRefines
      (fun t s => StateRel scalarRel ((view.free localLoc).publish tag) ((owners.emptyPayload call).erase call)
        t s ∧ PublicAt scalarRel t.heap s.heap loc)
      [3, 1, 1, 1] (.inl (freeThenExit localLoc localTag call)) target
      (.inl (writeThenFree loc via localLoc localTag call)) source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.post_g_suffix
    related wf retag owned numeric cleanup targetZero zeroRel

/-- Schedule the selected slot alone. Every complete four-selection target
run has a six-selection source match, with both slots returning the empty
value, the final state relation, and all peer evidence. The caller supplies
the chosen thread relation's evidence for the returned values. -/
theorem post_g_suffix_in_pool {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {threadRel : Nat → Thread → Thread → Prop}
    {target source : Pool} {i : Nat} {call : CallId} {tag : Tag} {loc localLoc : Location}
    {via localTag : Sparse.NumericTag}
    (related : PoolRel scalarRel view owners threadRel target source) (wf : Source.StateWF source.state)
    (retag : ActivatedRetag source.state call tag loc)
    (owned : ProtectedScalar view owners source.state call tag loc)
    (numeric : tag.getLast? = some via)
    (cleanup : LocalCleanup target.state source.state loc localLoc localTag)
    (targetZero : target.state.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0))
    (targetAt : target.threads[i]? = some (.inl (freeThenExit localLoc localTag call)))
    (sourceAt : source.threads[i]? = some (.inl (writeThenFree loc via localLoc localTag call)))
    (returned : threadRel i (.inr (.val [])) (.inr (.val []))) :
    (∃ target', Concurrent.PoolSteps SuffixStep target (List.replicate 4 i) target') ∧
    ∀ {target'}, Concurrent.PoolSteps SuffixStep target (List.replicate 4 i) target' →
      ∃ source', Concurrent.PoolSteps SuffixStep source (List.replicate 6 i) source' ∧
        target'.threads[i]? = some (.inr (.val [])) ∧ source'.threads[i]? = some (.inr (.val [])) ∧
        PoolRel scalarRel ((view.free localLoc).publish tag) ((owners.emptyPayload call).erase call)
          threadRel target' source' ∧ PublicAt scalarRel target'.state.heap source'.state.heap loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.post_g_suffix_in_pool
    related wf retag owned numeric cleanup targetZero zeroRel targetAt sourceAt returned

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
