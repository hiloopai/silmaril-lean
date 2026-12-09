module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open OpenCall (Program ResultRel seq)

/-- Finite changes admitted by components at other indices. The contract
ranges over all other indices so it remains valid as the pool grows. -/
inductive Foreign {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (i : Nat) :
    Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop where
  | refl {t s} : Foreign slots i t s t s
  | step {j : Nat} {t s u v t' s' : Sparse.State} : j ≠ i →
      (slots j).effect t s u v → Foreign slots i u v t' s' → Foreign slots i t s t' s'

/-- A source-only prefix to the ready fork under every admitted foreign
change. Its effect summarizes the actual no-fork trace. The target state
is unchanged during that trace. -/
structure ForkReplay {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (i : Nat) (entry ready : Source.Expr)
    (t s : Sparse.State) where
  after : Sparse.State → Sparse.State → Sparse.State
  run : ∀ {u v}, Foreign slots i t s u v →
    ∃ n, Trace source n (entry, v) (ready, after u v) ∧ (slots i).effect u v u (after u v)

/-- An ordinary slot keeps its coherent witness. A discard is a paired,
state-preserving binding step into another certificate. A pending fork
certifies both continuations recursively, with the child available at
each still fresh physical index. -/
inductive At {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (size : Nat) :
    Nat → Nat → Sparse.State → Sparse.State → Thread → Thread → Prop where
  | ordinary {i rank t s a b} : SlotRelated (slots i) rank a b t s → At slots size i rank t s a b
  | discard {i rank t s} {a b : Source.Expr} (v w : Source.Result) :
      At slots size i rank t s (asThread a) (asThread b) →
      At slots size i rank t s (.inl (seq v.toExpr a)) (.inl (seq w.toExpr b))
  | pending {i rank t s} {pt ps ct cs : Source.Expr} (childRank : Nat → Nat) :
      At slots size i rank t s (.inl (seq (.val [.poison]) pt)) (.inl (seq (.val [.poison]) ps)) →
      (∀ j, size ≤ j → At slots size j (childRank j) t s (asThread ct) (asThread cs)) →
      At slots size i rank t s (.inl (seq (.fork ct) pt)) (.inl (seq (.fork cs) ps))

  | replayFork {i rank t s} {pt ps ct cs entry : Source.Expr}
      (replay : ForkReplay slots i entry (seq (.fork cs) ps) t s) (childRank : Nat → Nat) :
      (∀ {u v}, Foreign slots i t s u v →
        At slots size i rank u (replay.after u v)
          (.inl (seq (.val [.poison]) pt)) (.inl (seq (.val [.poison]) ps))) →
      (∀ {u v}, Foreign slots i t s u v → ∀ j, size ≤ j →
        At slots size j (childRank j) u (replay.after u v) (asThread ct) (asThread cs)) →
      At slots size i rank t s (.inl (seq (.fork ct) pt)) (asThread entry)

/-- Compose a paired fork directly from the parent's residual code and
child certificates. The actual poison discard remains a physical step. -/
theorem At.fork {target source : Program} {observe : ResultRel}
    {slots : Nat → Component target source observe} {size i rank : Nat} {t s : Sparse.State}
    {pt ps ct cs : Source.Expr}
    (parent : At slots size i rank t s (asThread pt) (asThread ps))
    (childRank : Nat → Nat)
    (child : ∀ j, size ≤ j → At slots size j (childRank j) t s (asThread ct) (asThread cs)) :
    At slots size i rank t s (.inl (seq (.fork ct) pt)) (.inl (seq (.fork cs) ps)) :=
  .pending childRank (.discard (.val [.poison]) (.val [.poison]) parent) child

@[expose] def Related {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (r : Nat → Nat) (t s : Example18.Pool) : Prop :=
  t.threads.length = s.threads.length ∧
    ∀ i a b, t.threads[i]? = some a → s.threads[i]? = some b →
      At slots t.threads.length i (r i) t.state s.state a b

/-- Give a newly appended child its initial rank at its actual index. -/
@[expose] def register (r : Nat → Nat) (fresh rank : Nat) (j : Nat) : Nat :=
  if j = fresh then rank else r j

/-- Safety and observations at original and appended slots, and fair
divergence on the actual growing pools. -/
@[expose] def Adequacy (target source : Program) (observe : ResultRel) (t s : Example18.Pool) : Prop :=
  Entry.Interleaved.FinitePools.Fork.Finite.Safe target t ∧
  (∀ {schedule : List Nat} {last : Example18.Pool} {i : Nat} {value : Source.Result}, Entry.Interleaved.FinitePools.Fork.Finite.Steps target t schedule last →
    last.threads[i]? = some (.inr value) →
    ∃ (js : List Nat) (s' : Example18.Pool) (w : Source.Result), Entry.Interleaved.FinitePools.Fork.Finite.Steps source s js s' ∧
      s'.threads[i]? = some (.inr w) ∧ observe value w) ∧
  ((∃ run : Entry.Interleaved.FinitePools.Fork.Fair.Run target t, run.Fair) →
    ∃ run : Entry.Interleaved.FinitePools.Fork.Fair.Run source s, run.Fair)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
