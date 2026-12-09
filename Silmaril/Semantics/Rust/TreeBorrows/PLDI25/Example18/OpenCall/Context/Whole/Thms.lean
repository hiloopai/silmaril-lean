module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Harness

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open PhaseScheduler (Model)
open OpenCall (Program Function ScalarRel ResultRel)

/-- Compose the two local lookup interpretations across the actual activation and cleanup. -/
theorem caller_tail {m : Model}
    (fContract : LookupRel m.targetProgram m.sourceProgram m.resultRel m.resultRel (fun _ _ _ => Reserved m))
    (gContract : ∀ entryT entryS, LookupRel m.targetProgram m.sourceProgram m.resultRel m.resultRel
      (fun _ _ _ => CallOwnership m m.allowed entryT entryS))
    {fnF fnG : Function}
    (atF : m.sourceProgram "f" = some fnF) (atG : m.sourceProgram "g" = some fnG)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : m.resultRel (.val []) (.val []))
    {t s : Sparse.State} (beforeF : Reserved m t s) :
    AtAll m.targetProgram m.sourceProgram (CallerWorld m.targetProgram m.sourceProgram m.scalarRel) m.resultRel
      (Entry.beforeF m.cell m.call m.argFT m.argGT true) t
      (Entry.beforeF m.cell m.call m.argFS m.argGS false) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.caller_tail fContract gContract atF atG argsF argsG outside zero empty beforeF

/-- Match the closed literal InitCall entry under the certified installed tables. -/
theorem literal_entry {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag} {env : Environment} {t s : Sparse.State}
    (tables : Tables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val []))
    (init : Initial allowed scalar args view owners loc old env t s)
    {argFT argFS argGT argGS : Source.Result}
    (argsF : args argFT argFS) (argsG : args argGT argGS) :
    AtAll target source (CallerWorld target source scalar) args
      (Entry.Allocation.entryExpr (.pointer loc old) argFT argGT true) t
      (Entry.Allocation.entryExpr (.pointer loc old) argFS argGS false) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.literal_entry tables outside zero empty init argsF argsG

/-- Close the three free operands with the executable binder semantics. -/
theorem close_expression {allowed : Sparse.Place → Prop} {scalar : ScalarRel} {args : ResultRel}
    {view : HeapletView} {owners : CallMap} {loc : Location} {old : Sparse.NumericTag}
    {env : Environment} {t s : Sparse.State}
    (init : Initial allowed scalar args view owners loc old env t s)
    {vf wf vg wg : Source.Result}
    (atF : env.lookup "f_closure_arg" = some (vf, wf)) (atG : env.lookup "g_closure_arg" = some (vg, wg))
    (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (expression target) =
      Entry.Allocation.entryExpr (.pointer loc old) (if target then vf else wf) (if target then vg else wg) target :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.close_expression init atF atG target

/-- Relate the whole frozen expression under related closing substitutions and checked caller ownership. -/
theorem open_example18 {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag}
    (tables : Tables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val [])) :
    OpenFrom target source (Initial allowed scalar args view owners loc old)
      (CallerWorld target source scalar) args (expression true) (expression false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.open_example18 tables outside zero empty

/-- Match any actual finite target return by threading the physical source traces. -/
theorem finite_returns {target source : Program} {world : World} {observe : ResultRel}
    {n : Nat} {a b lastT : Source.Expr} {t s finalT : Sparse.State} {v : Source.Result}
    (sim : AtAll target source world observe a t b s)
    (actual : Source.Steps (Entry.Scheduled.Head target) n a t lastT finalT) (returned : lastT.toResult = some v) :
    ∃ w count finalS, Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr finalS ∧
      world finalT finalS ∧ observe v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.finite_returns sim actual returned

/-- The certified supplied-heap harness has a physical target return. -/
theorem closed_terminates {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag} {env : Environment} {t s : Sparse.State}
    (tables : Tables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : scalar (.integer 0) (.integer 0))
    (init : Initial allowed scalar args view owners loc old env t s)
    {argFT argFS argGT argGS : Source.Result}
    (argsF : args argFT argFS) (argsG : args argGT argGS) :
    ∃ count finalT, Source.Steps (Entry.Scheduled.Head target) count
      (Entry.Allocation.entryExpr (.pointer loc old) argFT argGT true) t (.val []) finalT :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.closed_terminates tables outside zero init argsF argsG

/-- Run the concrete entry and close the calls using the local contracts at
the model chosen by allocation. The premises certify only the two callees. -/
theorem literal_entry_with {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag} {env : Environment} {t s : Sparse.State}
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val []))
    (init : Initial allowed scalar args view owners loc old env t s)
    {argFT argFS argGT argGS : Source.Result}
    (argsF : args argFT argFS) (argsG : args argGT argGS)
    (contracts : ∀ block, Entry.Allocation.FreshBlock s.heap block →
      LocalCalls (Entry.Scheduled.model target source allowed scalar args view owners
        s loc old block argFT argFS argGT argGS)) :
    AtAll target source (CallerWorld target source scalar) args
      (Entry.Allocation.entryExpr (.pointer loc old) argFT argGT true) t
      (Entry.Allocation.entryExpr (.pointer loc old) argFS argGS false) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.literal_entry_with outside zero empty init argsF argsG contracts

/-- Match literal entry with contracts for f and g in the original tables. -/
theorem literal_entry_at {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag} {env : Environment} {t s : Sparse.State}
    (tables : CallTables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val []))
    (init : Initial allowed scalar args view owners loc old env t s)
    {argFT argFS argGT argGS : Source.Result}
    (argsF : args argFT argFS) (argsG : args argGT argGS) :
    AtAll target source (CallerWorld target source scalar) args
      (Entry.Allocation.entryExpr (.pointer loc old) argFT argGT true) t
      (Entry.Allocation.entryExpr (.pointer loc old) argFS argGS false) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.literal_entry_at tables outside zero empty init argsF argsG

/-- Relate the whole expression with contracts for its two called functions. -/
theorem open_example18_at {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag}
    (tables : CallTables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val [])) :
    OpenFrom target source (Initial allowed scalar args view owners loc old)
      (CallerWorld target source scalar) args (expression true) (expression false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.open_example18_at tables outside zero empty

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
