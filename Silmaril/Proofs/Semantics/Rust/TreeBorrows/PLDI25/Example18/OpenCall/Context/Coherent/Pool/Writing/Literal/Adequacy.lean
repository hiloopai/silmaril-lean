module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Components
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Cursor

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ScalarRel ResultRel callExpr)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole (CallTables)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate Policy Keeps StablePermit)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers

variable {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}

theorem calls_of_tables
    (tables : CallTables m.targetProgram m.sourceProgram m.allowed m.scalarRel m.resultRel)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ q, m.allowed q → q.location.1 ≠ m.loc.1) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Calls m := by
  have resolve {name : String} {a b : Source.Result} (site : name = "f" ∨ name = "g")
      (found : ∃ fnS, m.sourceProgram name = some fnS) (args : m.resultRel a b) :
      Installed m (callExpr name a) (callExpr name b) := by
    obtain ⟨fnS, atS⟩ := found
    obtain ⟨_, atT, body⟩ := tables.related name site fnS atS
    exact .call args atT atS (body a b args)
  exact ⟨resolve (.inl rfl) tables.f argsF, resolve (.inr rfl) tables.g argsG, outside, zero⟩

def caller (policy : Policy m p) (calls : Calls m) :
    Component m.targetProgram m.sourceProgram Eq where
  world := CallerWorld m p
  sim := {
    related := CallerRel m p
    state := fun held => ⟨held.2.1, _, _, held.2.2⟩
    finish := by
      intro _ _ _ _ held done
      obtain ⟨n, v, back, run, world, result, _⟩ := finish held done
      exact ⟨v, n, back, run, world, result⟩
    ready := fun held running => ready calls held.2.2 running
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, r, back, run, rank, rest, _⟩ := advance policy calls held actual
      exact ⟨n, r, back, run, rank, rest⟩ }
  effect t s t' s' := Keeps p t t' ∧ Keeps p s s'
  advance := advance policy calls
  finish := finish

def components (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w) :
    Nat → Component m.targetProgram m.sourceProgram Eq :=
  Writing.componentsWith (caller policy calls) tables

theorem compatible (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w) :
    Compatible (components policy calls tables) := by
  refine Writing.compatibleWith (caller policy calls) tables (fun h => h) ?_ ?_
  · intro _ _ _ _ _ _ _ permits effect held
    exact ⟨held.1, Writing.effect_permits permits effect,
      cursor_frame policy.toSeparate tables.values permits held.2.2 effect⟩
  · intro _ _ _ _ effect ⟨permits, a, b, cursor⟩
    exact ⟨Writing.effect_permits permits effect, a, b,
      cursor_frame policy.toSeparate tables.values permits cursor effect⟩

theorem related (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w)
    {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (cursor : Cursor m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Pool.Related (components policy calls tables) (fun i => if i = 0 then Callee.rank (asThread a) else 0)
      (physical a peerT t) (physical b peerS s) :=
  Writing.mixed_relatedWith (caller policy calls) tables ⟨rfl, permits, cursor⟩ permits cycle

theorem mixed_adequacy (policy : Policy m p) (calls : Calls m) (tables : Loop.Tables m p v w)
    {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (cursor : Cursor m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Adequacy m.targetProgram m.sourceProgram (physical a peerT t) (physical b peerS s) := by
  have held := related policy calls tables cursor permits cycle
  obtain ⟨fair, returns, safe⟩ := Pool.adequacy (compatible policy calls tables) held
  refine ⟨fair, ?_, safe⟩
  intro _ _ _ _ run result
  obtain ⟨js, last, _, matched, atLast, rfl⟩ := returns run result
  exact ⟨js, last, matched, atLast⟩

private theorem separate_after_entry {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap} {s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {block : Block} {argFT argFS argGT argGS : Source.Result}
    (permit : StablePermit p s) (fresh : Allocation.FreshBlock s.heap block)
    (otherRef : p.location.1 ≠ loc.1) (publicPeer : ¬ view.privateAt owners p.location) :
    Separate (Scheduled.model programT programS allowed scalar args view owners s loc old block
      argFT argFS argGT argGS) p := by
  obtain ⟨v, found⟩ := permit.allocated
  have otherCell : p.location.1 ≠ block :=
    Nat.ne_of_lt (fresh.above p.location (by rw [found]; rfl))
  refine ⟨otherCell, otherRef, ?_⟩
  intro privateAt
  rcases privateAt with (same | privateByte) | ⟨c, tag, payload, active, own, member⟩
  · exact otherCell (congrArg Prod.fst same)
  · exact publicPeer (.inl privateByte)
  · by_cases atCall : c = s.nextCall
    · subst c
      simp [Scheduled.model, Entry.ownCall] at own
      subst payload
      have eq := List.mem_singleton.mp member
      exact otherRef (congrArg (fun entry : Tag × Location => entry.2.1) eq)
    · have before : owners c = some payload := by simpa [Scheduled.model, Entry.ownCall, atCall] using own
      exact publicPeer (.inr ⟨c, tag, payload, active, before, member⟩)

theorem literal_cursor {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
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
    :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalar args view owners s loc old block
        argFT argFS argGT argGS
      Policy m p ∧ Calls m ∧
        Cursor m (Scheduled.initial t loc old argFT argGT true) (Scheduled.initial s loc old argFS argGS false) := by
  obtain ⟨block, t', s', fresh, left, right, reserved, site⟩ :=
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init.literal_prefixes_core (programT := programT) (programS := programS) (resultRel := args)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS byte bounds writes otherRef
  let m := Scheduled.model programT programS allowed scalar args view owners s loc old block
    argFT argFS argGT argGS
  have policy : Policy m p := ⟨separate_after_entry permits.2 fresh peerAway publicPeer, calleeAway⟩
  have calls : Calls m := calls_of_tables tables argF argG otherRef zero
  have cursor : Cursor m (Scheduled.initial t loc old argFT argGT true)
      (Scheduled.initial s loc old argFS argGS false) :=
    .entry (n := 11) left right (.reserved calls.f reserved site)
  exact ⟨block, policy, calls, cursor⟩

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
      (initial t loc old argFT argGT peerT true) (initial s loc old argFS argGS peerS false) := by
  obtain ⟨_, policy, calls, cursor⟩ :=
    literal_cursor (programT := programT) (programS := programS)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS byte bounds tables argF argG writes otherRef zero
      permits peerAway publicPeer calleeAway
  exact mixed_adequacy policy calls ⟨loopT, loopS, values⟩ cursor permits cycle

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
