module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Cursor

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal

open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate Policy Keeps)
open Entry
open Entry.Interleaved.FinitePools.Readers
open OpenCall (Program ScalarRel ResultRel)
open OpenCall.Context.Whole (CallTables)

variable {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}

/-- Transport the unfinished literal entry and its actual Reserved endpoint, or transport
the current post-entry phase. The slot expressions stay fixed. -/
theorem cursor_frame (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (cursor : Cursor m (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    Cursor m (a, t') (b, s') :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.cursor_frame
    sep values held cursor effect

/-- Match an actual caller step with a successor-closed witness and preserve the peer byte
and tree on both sides. -/
theorem advance (policy : Policy m p) (calls : Calls m)
    {r : Nat} {t s next : Config} (held : CallerRel m p r t s) (actual : Edge m.targetProgram t next) :
    ∃ n r' back, Trace m.sourceProgram n s back ∧ (n = 0 → r' < r) ∧ CallerRel m p r' next back ∧
      (Keeps p t.2 next.2 ∧ Keeps p s.2 back.2) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.advance
    policy calls held actual

/-- Resolve only the two actual installed caller lookups and substitute their related
arguments. -/
theorem calls_of_tables
    (tables : CallTables m.targetProgram m.sourceProgram m.allowed m.scalarRel m.resultRel)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ q, m.allowed q → q.location.1 ≠ m.loc.1) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Calls m :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.calls_of_tables
    tables argsF argsG outside zero

/-- Place the literal caller at zero and reuse the physical writer at one. -/
def components (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w) :
    Nat → Component m.targetProgram m.sourceProgram Eq :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.components
    policy calls tables

/-- Every authorized writer selection preserves the caller component and its completed world
at the existing rank. Caller selections retain the writer permit. -/
theorem compatible (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w) :
    Compatible (components policy calls tables) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.compatible
    policy calls tables

/-- Apply the fixed-pool scheduler at any checked physical caller and writer cursor. -/
theorem mixed_adequacy (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w)
    {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (cursor : Cursor m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Adequacy m.targetProgram m.sourceProgram (physical a peerT t) (physical b peerS s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.mixed_adequacy
    policy calls tables cursor permits cycle

/-- From literal singleton-root InitCall on each side, match arbitrary schedules of the
caller and one certified cyclic writer. The initial ownership and peer permits supply
local progress. -/
theorem literal_adequacy {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    {peerT peerS : Source.Expr}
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
    (values : scalar v w) (cycle : Cycle p v w peerT peerS) :
    Adequacy programT programS
      (initial t loc old argFT argGT peerT true) (initial s loc old argFS argGS peerS false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.literal_adequacy
    related wfT wfS rootT rootS byte bounds tables argF argG
    writes otherRef zero permits peerAway publicPeer calleeAway loopT loopS values cycle

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
