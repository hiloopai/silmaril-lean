module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ResultRel overwrite seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent (Trace bind_edge)
open Example18.OpenCall.Context.Coherent.Pool (Component)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.PhaseScheduler.Peer (Permit)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

theorem preserve_foreign {i : Nat} {t s u v : Sparse.State}
    (history : Foreign slots i t s u v) {Inv : Sparse.State → Sparse.State → Prop}
    (initial : Inv t s)
    (keeps : ∀ {j a b a' b'}, j ≠ i → (slots j).effect a b a' b' → Inv a b → Inv a' b') :
    Inv u v := by
  induction history with
  | refl => exact initial
  | step apart effect _ ih => exact ih (keeps apart effect initial)

theorem store_trace {program : Program} {p : Sparse.Place} {s : Sparse.State}
    (permit : Permit p s) (value : Sparse.Scalar) (tail : Source.Expr) :
    Trace program 2 (seq (Callee.store p value) tail, s) (tail, overwrite s p.location value) := by
  obtain ⟨old, present⟩ := permit.allocated
  obtain ⟨tree, lookup, access⟩ := permit.fixedTree
  let after := overwrite s p.location value
  let write : Source.PrimStep (Entry.Allocation.Head program) (seq (Callee.store p value) tail) s
      (seq (.val [.poison]) tail) after [] :=
    ⟨[.letRhs none tail], _, _, rfl, rfl, .entry (.openCall (OpenCall.fixed_write permit.size present lookup access))⟩
  exact ⟨_, after, allocation_step write, tail, after,
    allocation_step (bind_edge none (.val [.poison]) tail after), rfl, rfl⟩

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
      (asThread (seq (Callee.store p value) (seq (.fork cs) ps))) := by
  let replay : ForkReplay slots i (seq (Callee.store p value) (seq (.fork cs) ps)) (seq (.fork cs) ps) t s :=
    ⟨fun _ v => overwrite v p.location value,
      fun history => ⟨2, store_trace (permit history) value _, allowed history⟩⟩
  exact .replayFork replay childRank (fun history => .discard (.val [.poison]) (.val [.poison]) (parent history)) child

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
