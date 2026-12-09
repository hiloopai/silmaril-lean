module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ResultRel)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

variable {target source : Program} {world : World} {observe : ResultRel}
variable {sim : Simulation target source world observe}

theorem bounded {rank : Nat} {t s : Config} (held : sim.related rank t s) (budget : Nat) :
    MatchAt target source world observe budget rank t.1 t.2 s.1 s.2 := by
  induction budget generalizing rank t s with
  | zero => exact sim.state held
  | succ budget ih =>
    refine ⟨sim.state held, ?_⟩
    cases status : t.1.toResult with
    | some v =>
      obtain ⟨w, count, state, trace, kept, seen⟩ := sim.finish held status
      exact .inl ⟨v, w, count, state, rfl, trace, kept, seen⟩
    | none =>
      obtain ⟨t', step⟩ := sim.ready held status
      refine .inr ⟨rfl, ⟨t'.1, t'.2, step⟩, ?_⟩
      intro out state actual
      obtain ⟨count, rank', s', trace, smaller, later⟩ := sim.advance (t' := (out, state)) held actual
      exact ⟨count, rank', s'.1, s'.2, trace, smaller, ih later⟩

def of_uniform (uniform : UniformAdvance target source world observe) :
    Simulation target source world observe where
  related := AllBudgets target source world observe
  state held := held 0
  finish held ready := match_return (held 1) ready
  ready held running := by
    rcases (held 1).2 with ⟨_, _, _, _, ready, _⟩ | ⟨_, ⟨out, state, edge⟩, _⟩
    · simp [running] at ready
    · exact ⟨(out, state), edge⟩
  advance := uniform

theorem of_uniform_related (uniform : UniformAdvance target source world observe)
    {rank : Nat} {t s : Config} :
    (of_uniform uniform).related rank t s ↔ AllBudgets target source world observe rank t s :=
  Iff.rfl

theorem advance_trace {rank n : Nat} {t s t' : Config}
    (held : sim.related rank t s) (run : Trace target n t t') :
    ∃ count rank' s', Trace source count s s' ∧ sim.related rank' t' s' ∧
      (count = 0 → rank' ≤ rank ∧ (0 < n → rank' < rank)) := by
  induction n generalizing rank t s with
  | zero =>
    obtain ⟨expression, state⟩ := run
    have same := Prod.ext expression state
    subst t'
    exact ⟨0, rank, s, ⟨rfl, rfl⟩, held, fun _ => ⟨Nat.le_refl _, nofun⟩⟩
  | succ n ih =>
    obtain ⟨out, state, step, tail⟩ := run
    obtain ⟨first, middleRank, mid, firstTrace, smaller, later⟩ :=
      sim.advance (t' := (out, state)) held step
    obtain ⟨rest, rank', s', restTrace, final, bound⟩ := ih later tail
    refine ⟨first + rest, rank', s', trace_append firstTrace restTrace, final, ?_⟩
    intro zero
    have firstZero : first = 0 := by omega
    have restZero : rest = 0 := by omega
    have strict := Nat.lt_of_le_of_lt (bound restZero).1 (smaller firstZero)
    exact ⟨Nat.le_of_lt strict, fun _ => strict⟩

theorem match_stream {initialT initialS : Config} {rank : Nat}
    (run : Stream target initialT) (held : sim.related rank initialT initialS) :
    Nonempty (Match sim run initialS rank) := by
  let Boundary (n : Nat) := {p : Nat × Config // sim.related p.1 (run.point n) p.2}
  let seed : Boundary 0 := ⟨(rank, initialS), run.start.symm ▸ held⟩
  let choose (n : Nat) (p : Boundary n) := advance_trace p.property (run.steps n)
  let count (n : Nat) (p : Boundary n) := (choose n p).choose
  let nextRank (n : Nat) (p : Boundary n) := (choose n p).choose_spec.choose
  let outcome (n : Nat) (p : Boundary n) := (choose n p).choose_spec.choose_spec
  let next (n : Nat) (p : Boundary n) : Boundary (n + 1) :=
    ⟨(nextRank n p, (outcome n p).choose), (outcome n p).choose_spec.2.1⟩
  let chain : (n : Nat) → Boundary n := Nat.rec seed next
  refine ⟨⟨fun n => (chain n).val.2, fun n => (chain n).val.1, fun n => count n (chain n),
    rfl, rfl, fun n => (chain n).property, ?_, ?_⟩⟩
  · intro n
    exact (outcome n (chain n)).choose_spec.1
  · intro n zero
    exact ((outcome n (chain n)).choose_spec.2.2 zero).2 (run.positive n)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
