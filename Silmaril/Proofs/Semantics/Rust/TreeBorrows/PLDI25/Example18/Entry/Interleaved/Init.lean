module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Certify
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open Entry.Allocation (callBody localBody newPlace retagPlace callsWith entryExpr)
open OpenCall (Program seq)
open PhaseScheduler (entryT entryS)

private theorem lift_head {raw checked : Source.HeadRelation} {e last : Source.Expr} {s final : Sparse.State}
    {n : Nat} (lift : ∀ {a b u v}, raw a u b v [] → checked a u b v [])
    (run : Source.Steps raw n e s last final) : Source.Steps checked n e s last final := by
  induction n generalizing e s with
  | zero => exact run
  | succ n ih =>
    obtain ⟨out, next, ⟨k, r, r', input, output, edge⟩, rest⟩ := run
    exact ⟨out, next, ⟨k, r, r', input, output, lift edge⟩, ih rest⟩

private theorem under_let {head : Source.HeadRelation} {e out body : Source.Expr}
    {x : Option String} {s next : Sparse.State} (edge : Source.PrimStep head e s out next []) :
    Source.PrimStep head (.letE x e body) s (.letE x out body) next [] := by
  obtain ⟨k, input, output, rfl, rfl, raw⟩ := edge
  exact ⟨k ++ [.letRhs x body], input, output,
    by simp [Source.fill, List.foldl_append, Source.Frame.fill],
    by simp [Source.fill, List.foldl_append, Source.Frame.fill], raw⟩

private theorem under_let_run {head : Source.HeadRelation} {e out body : Source.Expr}
    {x : Option String} {s next : Sparse.State} {n : Nat} (run : Source.Steps head n e s out next) :
    Source.Steps head n (.letE x e body) s (.letE x out body) next := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨e', mid, edge, tail⟩ := run
    exact ⟨_, mid, under_let edge, ih tail⟩

private theorem append {head : Source.HeadRelation} {e mid out : Source.Expr}
    {s next final : Sparse.State} {a b : Nat}
    (first : Source.Steps head a e s mid next) (tail : Source.Steps head b mid next out final) :
    Source.Steps head (b + a) e s out final := by
  induction a generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := first
    exact tail
  | succ n ih =>
    obtain ⟨e', midState, edge, rest⟩ := first
    exact ⟨e', midState, edge, ih rest⟩

private theorem bind {program : Program} {referent localBlock : Block} {x : Option String}
    {e body out : Source.Expr} {s : Sparse.State} {r : Source.Result}
    (found : e.toResult = some r) (eq : body.bindResult x r = out) :
    Source.PrimStep (Head program referent localBlock) (.letE x e body) s out s [] :=
  ⟨[], _, _, rfl, eq.symm, .entry (.copyBind (.bind found)), trivial⟩

private theorem normalize_retag {program : Program} {s : Sparse.State} {referent : Block}
    (p : Sparse.Place) (c : CallId) (f g : Source.Result) (side : Bool) :
    Source.PrimStep (Head program referent p.location.1) (localBody (.place p) (.val [.callId c]) f g side)
      s (retagThen p c (beforeF p c f g side)) s [] := by
  have calls : callsWith (.place p) (.val [.callId c]) f g side = beforeF p c f g side := by
    cases side <;> rfl
  unfold localBody retagPlace retagThen seq
  rw [calls]
  exact under_let (bind (r := .place p) rfl (by simp [Expr.bindResult, Expr.subst, Result.toExpr]))

private theorem combine {program : Program} {s allocated last : Sparse.State} {loc : Location}
    {p : Sparse.Place} {value : Sparse.Scalar} {f g : Source.Result} {side : Bool}
    (allocation : Source.Steps (Head program loc.1 p.location.1) 4
      (newPlace value) (Entry.initCall s) (.place p) allocated)
    (retag : Source.Steps (Head program loc.1 p.location.1) 4
      (retagThen p s.nextCall (beforeF p s.nextCall f g side))
      allocated (beforeF p s.nextCall f g side) last) :
    Source.Steps (Head program loc.1 p.location.1) 12
      (entryExpr value f g side) s (beforeF p s.nextCall f g side) last := by
  let call : Source.Expr := .val [.callId s.nextCall]
  let bodyAfterAlloc := localBody (.var "x") call f g side
  have tail : Source.Steps (Head program loc.1 p.location.1) 6 (.letE (some "x") (.place p) bodyAfterAlloc)
      allocated (beforeF p s.nextCall f g side) last := by
    refine ⟨localBody (.place p) call f g side, allocated, bind (r := .place p) rfl ?_,
      retagThen p s.nextCall (beforeF p s.nextCall f g side), allocated, normalize_retag p _ f g side, retag⟩
    cases f <;> cases g <;> cases side <;>
      simp [bodyAfterAlloc, call, localBody, retagPlace, callsWith, seq, OpenCall.callExpr, Expr.bindResult, Expr.subst, Result.toExpr]
  have run : Source.Steps (Head program loc.1 p.location.1) 10 (callBody call value f g side)
      (Entry.initCall s) (beforeF p s.nextCall f g side) last :=
    append (under_let_run allocation) tail
  have start : Source.PrimStep (Head program loc.1 p.location.1) .initCall s call (Entry.initCall s) [] :=
    ⟨[], _, _, rfl, rfl, .entry (.initCallIS s), trivial⟩
  refine ⟨.letE (some "c") call (callBody (.var "c") value f g side), Entry.initCall s, under_let start,
    callBody call value f g side, Entry.initCall s, bind (r := .val [.callId s.nextCall]) rfl ?_, run⟩
  cases f <;> cases g <;> cases side <;>
    simp [call, callBody, localBody, newPlace, retagPlace, callsWith, seq, OpenCall.callExpr,
      Expr.bindResult, Expr.subst, Result.toExpr]

private theorem running {program : Program} {ref localBlock : Block} {e out : Source.Expr}
    {s next : Sparse.State} (edge : Source.PrimStep (Head program ref localBlock) e s out next []) :
    e.toResult = none := by
  obtain ⟨k, redex, reduct, input, output, raw, _⟩ := edge
  exact Source.prim_step_result_stuck (Scheduled.bounds program) ⟨k, redex, reduct, input, output, Or.inl raw⟩

private theorem to_prefix {program : Program} {ref localBlock : Block} {e out : Source.Expr}
    {s final : Sparse.State} {n : Nat} (live : out.toResult = none)
    (run : Source.Steps (Head program ref localBlock) n e s out final) :
    Prefix program ref localBlock n (.inl e, s) (.inl out, final) := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .done
  | succ n ih =>
    obtain ⟨mid, next, edge, tail⟩ := run
    have midLive : mid.toResult = none := by
      cases n with
      | zero =>
        obtain ⟨same, _⟩ := tail
        rwa [same]
      | succ n =>
        obtain ⟨_, _, nextEdge, _⟩ := tail
        exact running nextEdge
    exact .advance edge (by simpa only [asThread, midLive] using ih tail)

private theorem from_alloc {s next : Sparse.State} {v : Sparse.Scalar} {ref block : Block}
    (frame : Outside ref block (Allocation.withCell s block v) next) : Outside ref block s next := by
  refine ⟨frame.calls, ?_, ?_⟩
  · intro b hr hb
    rw [frame.blocks b hr hb]
    simp [Allocation.withCell, replaceBlock, hb]
  · intro l hr hb
    rw [frame.heap l hr hb]
    have ne : l ≠ (block, 0) := fun eq => hb (congrArg Prod.fst eq)
    simp [Allocation.withCell, ne]

theorem literal_prefixes_core {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
        m.loc (.reserved false) atFT atFS ∧
      Activation.Site m.cell m.loc m.root m.via m.call atFT atFS := by
  obtain ⟨_, _, openedT, openedS, linked, opened, bounded⟩ :=
    start_entry_call (programT := programT) (programS := programS) related wfT wfS bound
  obtain ⟨block, freshS, freshT, allocT, allocS, allocated, wfAT, wfAS, pointer, refT, refS, publicA,
    openedA, boundedA⟩ := Allocation.allocate_local_pointer (programT := programT) (programS := programS)
      linked openedT openedS ⟨rootT.allocated, rootT.root⟩ ⟨rootS.allocated, rootS.root⟩
      publicByte opened bounded
  obtain ⟨tag, atFT, atFS, tagEq, retagT, retagS, framed, _, _, _, _, site, outT, outS⟩ :=
    retag_setup_reserved (programT := programT) (programS := programS) allocated wfAT wfAS refT refS openedA
      boundedA pointer publicA argFT argFS argGT argGS
  subst tag
  have callSame : t.nextCall = s.nextCall := related.nextCall.symm
  have rawT := lift_head (fun edge => Allocation.Head.entry (program := programT) edge) retagT
  have rawS := lift_head (fun edge => Allocation.Head.entry (program := programS) edge) retagS
  rw [← callSame] at rawT
  have target := combine (Certify.alloc_run (referent := loc.1) freshT allocT)
    (Certify.retag_run pointer.size pointer.targetPointer rawT)
  have source := combine (Certify.alloc_run (referent := loc.1) freshS allocS)
    (Certify.retag_run pointer.size pointer.sourcePointer rawS)
  rw [callSame] at target
  refine ⟨block, atFT, atFS, freshS, to_prefix rfl target, to_prefix rfl source,
    ⟨⟨framed, ?_⟩, site⟩⟩
  intro p allowed
  exact Entry.public_store_after_entry wfT wfS freshS (from_alloc outT) (from_alloc outS)
    (otherBlocks p allowed) (writes p allowed)

theorem literal_prefixes {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      Scheduled.Reserved m atFT atFS := by
  obtain ⟨b, t', s', fresh, runT, runS, world, site⟩ :=
    literal_prefixes_core (programT := programT) (programS := programS)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS publicByte bound writes otherBlocks
  exact ⟨b, t', s', fresh, runT, runS, ⟨⟨tables, argsF, argsG, otherBlocks, zeroRel⟩, world, site⟩⟩

theorem literal_alias_prefixes_bounded {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      PhaseScheduler.Aliases.Reserved m atFT atFS ∧ OwnersBelow m.owners atFS.nextTag ∧
      (∀ p, Callee.PublicStore view owners loc t s p → p.location.1 ≠ loc.1 →
        Callee.PublicStore m.view m.owners loc atFT atFS p) := by
  obtain ⟨_, _, openedT, openedS, linked, opened, bounded⟩ :=
    start_entry_call (programT := programT) (programS := programS) related wfT wfS bound
  obtain ⟨block, freshS, freshT, allocT, allocS, allocated, wfAT, wfAS, pointer,
    publicA, openedA, boundedA⟩ :=
    Allocation.allocate_local_pointer_core (programT := programT) (programS := programS)
      (old := old) linked openedT openedS rootS.allocated publicByte opened bounded
  have apart := Nat.ne_of_lt (freshS.above loc rootS.allocated)
  obtain ⟨tag, atFT, atFS, tagEq, retagT, retagS, framed, wfFinalT, cleanup, boundedFinal, _,
      replayT, replayS, outT, outS⟩ :=
    retag_setup_reserved_with_aliases (programT := programT) (programS := programS)
      allocated wfAT wfAS (Allocation.keep_root_aliases ⟨rootT.allocated, rootT.tree⟩ apart)
      (Allocation.keep_root_aliases ⟨rootS.allocated, rootS.tree⟩ apart)
      openedA boundedA pointer publicA argFT argFS argGT argGS
  subst tag
  have callSame : t.nextCall = s.nextCall := related.nextCall.symm
  have rawT := lift_head (fun edge => Allocation.Head.entry (program := programT) edge) retagT
  have rawS := lift_head (fun edge => Allocation.Head.entry (program := programS) edge) retagS
  rw [← callSame] at rawT
  have target := combine (Certify.alloc_run (referent := loc.1) freshT allocT)
    (Certify.retag_run pointer.size pointer.targetPointer rawT)
  have source := combine (Certify.alloc_run (referent := loc.1) freshS allocS)
    (Certify.retag_run pointer.size pointer.sourcePointer rawS)
  rw [callSame] at target
  have shapeT := retag_replay_cousins wfAT allocated.nextTag.symm replayT
  have shapeS := retag_replay_cousins wfAS rfl replayS
  have keep p (site : Callee.PublicStore view owners loc t s p) (away : p.location.1 ≠ loc.1) :=
    Entry.public_store_after_entry (newTag := [old, s.nextTag + 1]) wfT wfS freshS
      (from_alloc outT) (from_alloc outS) away site
  exact ⟨block, atFT, atFS, freshS, to_prefix rfl target, to_prefix rfl source,
    ⟨⟨framed, fun p permit => keep p (writes p permit) (otherBlocks p permit)⟩,
      wfFinalT, rfl, cleanup, shapeT, shapeS⟩, boundedFinal, keep⟩

theorem literal_alias_prefixes {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      PhaseScheduler.Aliases.Reserved m atFT atFS ∧
      (∀ p, Callee.PublicStore view owners loc t s p → p.location.1 ≠ loc.1 →
        Callee.PublicStore m.view m.owners loc atFT atFS p) := by
  obtain ⟨block, target, source, fresh, preT, preS, held, _, keep⟩ :=
    literal_alias_prefixes_bounded (programT := programT) (programS := programS) (resultRel := resultRel)
      related wfT wfS rootT rootS publicByte bound writes otherBlocks
  exact ⟨block, target, source, fresh, preT, preS, held, keep⟩

theorem literal_prefixes_with_aliases {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧
      Prefix programT loc.1 block 12 (Scheduled.initial t loc old argFT argGT true) (entryT m atFT) ∧
      Prefix programS loc.1 block 12 (Scheduled.initial s loc old argFS argGS false) (entryS m atFS) ∧
      PhaseScheduler.RelatedPrograms m ∧ PhaseScheduler.Aliases.Reserved m atFT atFS := by
  obtain ⟨block, atFT, atFS, fresh, preT, preS, held, _⟩ :=
    literal_alias_prefixes (programT := programT) (programS := programS) (resultRel := resultRel)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS publicByte bound writes otherBlocks
  exact ⟨block, atFT, atFS, fresh, preT, preS, ⟨tables, argsF, argsG, otherBlocks, zeroRel⟩, held⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
