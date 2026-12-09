module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Lift

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal

open OpenCall (Program ScalarRel ResultRel)
open OpenCall.Context.Whole (CallTables)
open Entry
open Entry.Interleaved.FinitePools.Readers
open OpenCall.Context.Coherent.Pool.Writing

/-- Start the growing physical pool at literal InitCall with an admitted
cyclic writer and a memory-free spawning peer. The newly born slot has
its own certified result and the same scheduler observation as the old slots. -/
theorem literal_adequacy {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    {p : Sparse.Place} {v w : Sparse.Scalar} {peerT peerS : Source.Expr}
    (related : StateRel scalar view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (byte : PublicAt scalar t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : CallTables programT programS allowed scalar args)
    (argF : args argFT argFS) (argG : args argGT argGS)
    (writes : ∀ q, allowed q → Callee.PublicStore view owners loc t s q)
    (otherRef : ∀ q, allowed q → q.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0))
    (permits : Permits p t s) (peerAway : p.location.1 ≠ loc.1)
    (publicPeer : ¬ view.privateAt owners p.location) (calleeAway : ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (loopT : programT "spin" = some (Loop.fn p v)) (loopS : programS "spin" = some (Loop.fn p w))
    (values : scalar v w) (cycle : Cycle p v w peerT peerS) (parent child : Source.Result) :
    Adequacy programT programS Eq
      (withFork (OpenCall.Context.Coherent.Pool.Writing.Literal.initial t loc old argFT argGT peerT true) parent child)
      (withFork (OpenCall.Context.Coherent.Pool.Writing.Literal.initial s loc old argFS argGS peerS false) parent child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.literal_adequacy
    related wfT wfS rootT rootS byte bounds tables argF argG writes otherRef zero
    permits peerAway publicPeer calleeAway loopT loopS values cycle parent child

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
