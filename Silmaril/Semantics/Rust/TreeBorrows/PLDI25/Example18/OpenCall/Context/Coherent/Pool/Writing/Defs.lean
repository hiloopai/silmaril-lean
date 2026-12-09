module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing

open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open Entry.Interleaved.FinitePools.Readers.Loop (call body discard)
open OpenCall (overwrite)

/-- Each cycle dispatches the installed recursive body, overwrites the
public byte, and discards the poison. Neither side tests the old byte. -/
inductive Cycle (p : Sparse.Place) (v w : Sparse.Scalar) : Source.Expr → Source.Expr → Prop where
  | dispatch : Cycle p v w call call
  | store : Cycle p v w (body p v) (body p w)
  | bind : Cycle p v w discard discard

/-- Both physical heaps keep a one-byte write permit on the same public
place, with no protector in its block's tree. -/
@[expose] def Permits (p : Sparse.Place) (t s : Sparse.State) : Prop :=
  StablePermit p t ∧ StablePermit p s

/-- The peer either runs an administrative reduction or overwrites the
one certified place with the script's related pair of values. -/
inductive Effect (p : Sparse.Place) (v w : Sparse.Scalar) (t s : Sparse.State) :
    Sparse.State → Sparse.State → Prop where
  | pure : Effect p v w t s t s
  | store : Effect p v w t s (overwrite t p.location v) (overwrite s p.location w)

/-- The physical two-slot pool with the Example 18 caller at index zero. -/
@[expose] def physical (a b : Source.Expr) (s : Sparse.State) : Example18.Pool :=
  ⟨[asThread a, asThread b], s⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
