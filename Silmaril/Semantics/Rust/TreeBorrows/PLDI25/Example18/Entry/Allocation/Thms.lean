module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation

/-- The heap domain determines the allocator's block. -/
theorem fresh_block_unique {heap : Sparse.Heap} {a b : Block}
    (ha : FreshBlock heap a) (hb : FreshBlock heap b) : a = b :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.fresh_block_unique ha hb

theorem fresh_absent {h : Sparse.Heap} {b : Block} (fresh : FreshBlock h b) (off : Int) :
    h (b, off) = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.fresh_absent fresh off

theorem fresh_transfer {t s : Sparse.Heap} {b : Block}
    (domain : ∀ l, (s l).isSome = (t l).isSome) (fresh : FreshBlock s b) : FreshBlock t b :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.fresh_transfer domain fresh

theorem cell_lookup_other {s : Sparse.State} {b k : Block} {v : Sparse.Scalar}
    (ne : k ≠ b) : (withCell s b v).blocks k = s.blocks k :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.cell_lookup_other ne

theorem cell_heap_other {s : Sparse.State} {b : Block} {l : Location} {v : Sparse.Scalar}
    (ne : l.1 ≠ b) : (withCell s b v).heap l = s.heap l :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.cell_heap_other ne

/-- An initialized fresh allocation extends a well-formed physical state. -/
theorem state_with_cell_wf {s : Sparse.State} {b : Block} (wf : Source.StateWF s)
    (fresh : FreshBlock s.heap b) (value : Sparse.Scalar) : Source.StateWF (withCell s b value) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.state_with_cell_wf wf fresh value

/-- An ordinary write to the allocated root keeps its tree and changes the
selected scalar, independently of the previous byte. -/
theorem write_cell {program : OpenCall.Program} {s : Sparse.State} {b : Block}
    (old value : Sparse.Scalar) :
    Head program (.write (.place (cell s b)) (.val [value])) (withCell s b old)
      (.val [.poison]) (withCell s b value) [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.write_cell old value

/-- Run the allocation, initialization and result binding of the literal macro. -/
theorem steps_new_place {program : OpenCall.Program} {s : Sparse.State} {b : Block}
    (fresh : FreshBlock s.heap b) (wf : Source.StateWF s) (value : Sparse.Scalar) :
    Source.Steps (Head program) 4 (newPlace value) s (.place (cell s b)) (withCell s b value) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.steps_new_place fresh wf value

/-- Derive the common fresh one-scalar cell and execute the four literal
`new_place` reductions on each side. The initialized pointer cell, private
view, related well-formed states and retained referent/call facts are results. -/
theorem allocate_local_pointer {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag} {call : CallId}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t referent old) (rootS : RootReferent s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent)
    (opened : FreshEntryCall owners s call) (bounds : OwnersBelow owners s.nextTag) :
    ∃ block,
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let t' := withCell t block value
      let s' := withCell s block value
      let privateView := localView view p.location
      FreshBlock s.heap block ∧ FreshBlock t.heap block ∧
      Source.Steps (Head programT) 4 (newPlace value) t (.place p) t' ∧
      Source.Steps (Head programS) 4 (newPlace value) s (.place p) s' ∧
      StateRel scalarRel privateView owners t' s' ∧ Source.StateWF t' ∧ Source.StateWF s' ∧
      PointerCell privateView t' s' p referent old ∧
      RootReferent t' referent old ∧ RootReferent s' referent old ∧
      PublicAt scalarRel t'.heap s'.heap referent ∧
      FreshEntryCall owners s' call ∧ OwnersBelow owners s'.nextTag :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.allocate_local_pointer
    related wfT wfS rootT rootS publicByte opened bounds

/-- The twelve literal entry steps on each side execute the call opening,
local allocation and initialization, and function-entry retag in order.
They reach the call to `f` with the Reserved frame. -/
theorem init_allocate_retag {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t referent old) (rootS : RootReferent s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent) (bounds : OwnersBelow owners s.nextTag)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ block t' s',
      let c := s.nextCall
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let tag := [old, s.nextTag + 1]
      let owner := Entry.ownCall (Entry.ownCall owners c []) c [(tag, referent)]
      let privateView := localView view p.location
      let tCall := Entry.initCall t
      let sCall := Entry.initCall s
      Source.Steps (Head programT) 12 (entryExpr value argFT argGT true)
        t (Entry.beforeF p c argFT argGT true) t' ∧
      Source.Steps (Head programS) 12 (entryExpr value argFS argGS false)
        s (Entry.beforeF p c argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel privateView owner c tag p.location referent (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' referent p.location p.tag ∧
      OwnersBelow owner s'.nextTag ∧ PublicAt scalarRel t'.heap s'.heap referent ∧
      Activation.Site p referent old (s.nextTag + 1) c t' s' ∧
      FreshBlock s.heap block ∧
      Entry.Outside referent.1 block tCall t' ∧ Entry.Outside referent.1 block sCall s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.init_allocate_retag
    related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS

/-- Execute the same twelve literal steps with a single structural root and old aliases.
Retain the exact incoming nodes, and identify them as cousins of the fresh retag. -/
theorem init_allocate_retag_with_aliases {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {referent : Location} {old : Sparse.NumericTag}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t referent old) (rootS : RootWithAliases s referent old)
    (publicByte : PublicAt scalarRel t.heap s.heap referent) (bounds : OwnersBelow owners s.nextTag)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ block t' s',
      let c := s.nextCall
      let p := cell s block
      let value := Sparse.Scalar.pointer referent old
      let tag := [old, s.nextTag + 1]
      let owner := Entry.ownCall (Entry.ownCall owners c []) c [(tag, referent)]
      let privateView := localView view p.location
      let tCall := Entry.initCall t
      let sCall := Entry.initCall s
      Source.Steps (Head programT) 12 (entryExpr value argFT argGT true)
        t (Entry.beforeF p c argFT argGT true) t' ∧
      Source.Steps (Head programS) 12 (entryExpr value argFS argGS false)
        s (Entry.beforeF p c argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel privateView owner c tag p.location referent (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' referent p.location p.tag ∧
      OwnersBelow owner s'.nextTag ∧ PublicAt scalarRel t'.heap s'.heap referent ∧
      Entry.RetagReplay t t' referent old (s.nextTag + 1) c ∧
      Entry.RetagReplay s s' referent old (s.nextTag + 1) c ∧
      Activation.CousinAllocation t' referent old (s.nextTag + 1) c ∧
      Activation.CousinAllocation s' referent old (s.nextTag + 1) c ∧
      FreshBlock s.heap block ∧
      Entry.Outside referent.1 block tCall t' ∧ Entry.Outside referent.1 block sCall s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.init_allocate_retag_with_aliases
    related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
