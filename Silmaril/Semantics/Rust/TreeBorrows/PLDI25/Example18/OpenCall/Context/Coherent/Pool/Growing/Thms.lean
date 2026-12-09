module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Selection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open OpenCall (Program ResultRel overwrite seq)
open PhaseScheduler.Peer (Permit)
open Coherent (Trace)
open Entry.Interleaved.FinitePools
open Entry.Interleaved.FinitePools.Fork
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

/-- Transport the slot and all of its deferred continuations through a
foreign component effect at their original ranks. -/
theorem frame_at (compat : Compatible slots) {i j n r : Nat} {t s t' s' : Sparse.State}
    {a b : Thread} (selected : i < n) (apart : i ≠ j) (effect : (slots i).effect t s t' s')
    (held : At slots n j r t s a b) : At slots n j r t' s' a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.frame_at compat selected apart effect held

/-- A physical append narrows the set of fresh indices in every deferred
child certificate. The slot's current rank and threads are preserved. -/
theorem enlarge_at {n n' i r : Nat} {t s : Sparse.State} {a b : Thread}
    (size : n ≤ n') (held : At slots n i r t s a b) : At slots n' i r t s a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.enlarge_at size held

/-- Register the child witness only at the fresh index. Every old rank, including the
selected parent rank, stays fixed. -/
theorem register_child {r : Nat → Nat} {t s : Example18.Pool} {i rChild : Nat}
    {a b parentT parentS : Thread} {ct cs : Source.Expr}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (parent : At slots t.threads.length i (r i) t.state s.state parentT parentS)
    (child : At slots t.threads.length t.threads.length rChild t.state s.state (asThread ct) (asThread cs)) :
    Related slots (register r t.threads.length rChild)
      (replaceAndAppend t i parentT t.state [ct]) (replaceAndAppend s i parentS s.state [cs]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.register_child
    held atT atS parent child

/-- Replay the source prefix at the selected physical slot, then match the
singleton fork. Compatibility transports all foreign certificates through
the source effect, and the append registers only the new slot rank. -/
theorem replay_and_append (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i n childRank : Nat} {back : Sparse.State}
    {entry pt ps ct cs : Source.Expr} {spawned : List Source.Expr}
    (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inl (seq (.fork ct) pt)))
    (atS : s.threads[i]? = some (asThread entry))
    (actual : Fork.Step target t i spawned t')
    (replay : Trace source n (entry, s.state) (seq (.fork cs) ps, back))
    (effect : (slots i).effect t.state s.state t.state back)
    (parent : At slots t.threads.length i (r i) t.state back
      (.inl (seq (.val [.poison]) pt)) (.inl (seq (.val [.poison]) ps)))
    (child : At slots t.threads.length t.threads.length childRank t.state back (asThread ct) (asThread cs)) :
    let ready := s.replace i (.inl (seq (.fork cs) ps)) back
    spawned = [ct] ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) ready ∧
      ∃ s', Fork.Step source ready i [cs] s' ∧
        Related slots (register r t.threads.length childRank) t' s' ∧
        t'.threads[t.threads.length]? = some (asThread ct) ∧
        s'.threads[t.threads.length]? = some (asThread cs) ∧
        ∀ j, j < t.threads.length → register r t.threads.length childRank j = r j :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.replay_and_append
    compat held atT atS actual replay effect parent child

/-- Lift a local invariant through a finite sequence of admitted foreign changes. -/
theorem preserve_foreign {i : Nat} {t s u v : Sparse.State}
    (history : Foreign slots i t s u v) {Inv : Sparse.State → Sparse.State → Prop}
    (initial : Inv t s)
    (keeps : ∀ {j a b a' b'}, j ≠ i → (slots j).effect a b a' b' → Inv a b → Inv a' b') :
    Inv u v :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.preserve_foreign
    history initial keeps

/-- Execute an authorized tree-preserving store and discard the poison before continuing. -/
theorem store_trace {program : Program} {p : Sparse.Place} {s : Sparse.State}
    (permit : Permit p s) (value : Sparse.Scalar) (tail : Source.Expr) :
    Trace program 2 (seq (Callee.store p value) tail, s) (tail, overwrite s p.location value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.store_trace
    permit value tail

/-- Derive the local fork replay from the operational write permit and its stability.
The continuation and deferred child are certified in the overwritten world. -/
theorem certify_store_fork {size i rank : Nat} {t s : Sparse.State}
    {pt ps ct cs : Source.Expr} {p : Sparse.Place} {value : Sparse.Scalar}
    (permit : ∀ {u v}, Foreign slots i t s u v → Permit p v)
    (allowed : ∀ {u v}, Foreign slots i t s u v → (slots i).effect u v u (overwrite v p.location value))
    (parent : ∀ {u v}, Foreign slots i t s u v →
      At slots size i rank u (overwrite v p.location value) (asThread pt) (asThread ps))
    (childRank : Nat → Nat)
    (child : ∀ {u v}, Foreign slots i t s u v → ∀ j, size ≤ j →
      At slots size j (childRank j) u (overwrite v p.location value) (asThread ct) (asThread cs)) :
    At slots size i rank t s (.inl (seq (.fork ct) pt))
      (asThread (seq (Callee.store p value) (seq (.fork cs) ps))) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.certify_store_fork
    permit allowed parent childRank child

/-- The physical step for a certified pure prefix. -/
theorem discard_selected {program : Program} {pool : Example18.Pool} {i : Nat}
    {result : Source.Result} {tail : Source.Expr}
    (lookup : pool.threads[i]? = some (.inl (seq result.toExpr tail))) :
    Fork.Step program pool i [] (pool.replace i (asThread tail) pool.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.discard_selected
    lookup

/-- Invert an actual selection at a ready anonymous let in the growing runtime. -/
theorem discard_inv {program : Program} {pool out : Example18.Pool} {i : Nat}
    {result : Source.Result} {tail : Source.Expr} {spawned : List Source.Expr}
    (lookup : pool.threads[i]? = some (.inl (seq result.toExpr tail)))
    (actual : Fork.Step program pool i spawned out) :
    spawned = [] ∧ out = pool.replace i (asThread tail) pool.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.discard_inv lookup actual

/-- Match every actual selected step on the growing physical pools. An unmatched selection
strictly decreases its original slot rank and cannot spawn. A birth preserves all old
ranks. -/
theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {spawned : List Source.Expr}
    (held : Related slots r t s) (actual : Fork.Step target t i spawned t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → spawned = [] ∧ r' i < r i) ∧
      ∀ j, j < t.threads.length → (j ≠ i ∨ spawned ≠ []) → r' j = r j :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.selected
    compat held actual

/-- Keep the original physical schedule indices and match a finite prefix, including births. -/
theorem match_steps (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} (held : Related slots r t s) (run : Finite.Steps target t schedule last) :
    ∃ js r' s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧ Related slots r' last s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_steps
    compat held run

/-- Every live target selection is enabled at each reachable pool. -/
theorem target_safe (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    (held : Related slots r t s) : Finite.Safe target t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.target_safe
    compat held

/-- Match a finite result at its original or newly born physical slot. -/
theorem match_return (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} {i : Nat} {v : Source.Result}
    (held : Related slots r t s) (run : Finite.Steps target t schedule last)
    (found : last.threads[i]? = some (.inr v)) :
    ∃ js s' w, Finite.Steps source s js s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_return
    compat held run found

/-- Physically finish one source slot, retain all other ranks and transport
the finish effect through every other slot and deferred child witness. -/
theorem finish (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) :
    ∃ n r' s' w, Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧
      Related slots r' t s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w ∧
      ∀ j, j ≠ i → r' j = r j :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.finish compat held atT

/-- The actual results of two already returned slots satisfy the observation. -/
theorem observe_returned (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v w : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) (atS : s.threads[i]? = some (.inr w)) :
    observe v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.observe_returned
    compat held atT atS

/-- Reblock actual growing rounds, with a selected source completion when
an owed slot's target has returned. Boundaries advance through nonempty
intervals of target rounds and retain the physical schedule provenance. -/
theorem match_rounds (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, Related slots (ranks n) (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, index n < index (n + 1) ∧
          Fair.Segment (sp := source) run true (index n) (matched.pool n)
            (index (n + 1)) (matched.pool (n + 1)) (matched.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_rounds compat held run fair

/-- Combine the finite and fair consequences for the same related physical pools. -/
theorem adequacy (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s) :
    Adequacy target source observe t s := by
  refine ⟨target_safe compat held, fun run found => match_return compat held run found, ?_⟩
  rintro ⟨run, fair⟩
  obtain ⟨source, fairS, _⟩ := match_rounds compat held run fair
  exact ⟨source, fairS⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
