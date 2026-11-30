module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Simulation

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools (Footprint Policy pool)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed Programs)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open PhaseScheduler (Model)

private theorem endpoint_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : MatchedEndpointUsing m site framedRel fs plans t s := by
  obtain ⟨e, f, atT, atS, _⟩ := cycle_at rel.loop
  exact ⟨policy, rel, safe, progress_for ops rel safe, returns_for ops rel, ⟨e, atT⟩, ⟨f, atS⟩⟩

private theorem returned_later {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    {i : Nat} {v : Source.Result} (run : Finite.Steps program p schedule q)
    (returned : p.threads[i]? = some (.inr v)) : q.threads[i]? = some (.inr v) := by
  induction run with
  | refl => exact returned
  | @cons start next last j spawned schedule edge tail ih =>
    have apart : i ≠ j := by
      rintro rfl
      obtain ⟨e, running⟩ := Finite.selected_lookup edge
      rw [returned] at running
      cases running
    have old := (List.getElem?_eq_some_iff.mp returned).1
    have keeps := Fair.steps_other (.cons edge .refl) old (by simpa using apart)
    exact ih (keeps.trans returned)

theorem round_return {program : OpenCall.Program} {start : Pool} (run : Fair.Run program start)
    {k n i : Nat} {v : Source.Result} (before : k ≤ n) (returned : (run.pool k).threads[i]? = some (.inr v)) :
    (run.pool n).threads[i]? = some (.inr v) := by
  induction before with
  | refl => exact returned
  | step _ ih => exact returned_later (run.steps _) ih

private theorem round_safe {program : OpenCall.Program} {start : Pool}
    (run : Fair.Run program start) (safe : Finite.Safe program start) (n : Nat) :
    Finite.Safe program (run.pool n) := by
  induction n with
  | zero => rw [run.start]; exact safe
  | succ n ih => exact Finite.reachable_safe ih (run.steps n)

theorem adequacy_using {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : AdequacyUsing m site framedRel plans t s := by
  constructor
  · intro _ _ run
    obtain ⟨matched, fs', plans', lastS, aligned, sourceRun, policy', after, budget⟩ :=
      match_steps_for ops policy rel safe run
    exact ⟨matched, fs', plans', lastS, aligned, sourceRun, budget,
      endpoint_for ops policy' after (Finite.reachable_safe safe sourceRun)⟩
  · intro run fair
    obtain ⟨sourceRun, sourceFair, index, start, boundaries, rounds⟩ := match_rounds_for ops policy rel safe run fair
    have covers (n : Nat) : n ≤ index n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        obtain ⟨count, positive, endIndex, _⟩ := rounds n
        omega
    refine ⟨sourceRun, sourceFair, index, start, ?_, rounds, ?_⟩
    · intro n
      obtain ⟨fs', plans', policy', after, budget⟩ := boundaries n
      exact ⟨fs', plans', budget, endpoint_for ops policy' after (round_safe sourceRun safe n)⟩
    · intro k i v returned
      obtain ⟨_, _, _, after, _⟩ := boundaries k
      exact returns_for ops after (round_return run (covers k) returned)

theorem target_safe_using {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {plans : Plans} {t s : Pool}
    (adequate : AdequacyUsing m site framedRel plans t s) : Finite.Safe (installed m site).targetProgram t := by
  intro _ _ run _ _ running
  obtain ⟨_, _, _, _, _, _, _, atEnd⟩ := adequate.finite run
  exact atEnd.targetProgress running

theorem adequacy_of_related {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Adequacy m site plans t s :=
  adequacy_using (alias_operations programs) policy rel safe

theorem target_safe {m : Model} {site : Site} {plans : Plans} {t s : Pool}
    (adequate : Adequacy m site plans t s) : Finite.Safe (installed m site).targetProgram t :=
  target_safe_using adequate

theorem literal_adequacy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (targetFree : programT "spin" = none) (sourceFree : programS "spin" = none)
    (values : scalarRel site.targetValue site.sourceValue)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (peers : InitialPeers scalarRel site footprints plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (safe : Finite.Safe (Example18.Entry.Interleaved.FinitePools.Readers.Loop.install programS site.place site.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Programs m site ∧ Adequacy m site plans target source := by
  obtain ⟨block, policy, programs, rel⟩ := literal_related related wfT wfS rootT rootS publicByte bound tables
    targetFree sourceFree values argsF argsG writes otherBlocks zeroRel peers publicPeers pairwise
  exact ⟨block, programs, adequacy_of_related programs policy rel safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
