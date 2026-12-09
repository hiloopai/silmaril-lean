module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal

open OpenCall (seq)

/-- The child must take a physical discard before exposing its result. -/
@[expose] def childCode (value : Source.Result) : Source.Expr := seq (.val [.poison]) value.toExpr

/-- A memory-free spawning peer sits after the existing caller and
writer. Its parent and child return independent closed results. -/
@[expose] def withFork (pool : Example18.Pool) (parent child : Source.Result) : Example18.Pool :=
  ⟨pool.threads ++ [.inl (seq (.fork (childCode child)) parent.toExpr)], pool.state⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
