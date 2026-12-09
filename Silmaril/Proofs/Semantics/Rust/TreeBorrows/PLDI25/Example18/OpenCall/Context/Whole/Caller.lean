module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open PhaseScheduler (Model Active)

theorem caller_tail_at {m : Model}
    (fContract : LookupRelAt m.targetProgram m.sourceProgram "f" m.resultRel m.resultRel (fun _ _ => Reserved m))
    (gContract : ∀ entryT entryS, LookupRelAt m.targetProgram m.sourceProgram "g" m.resultRel m.resultRel
      (fun _ _ => CallOwnership m m.allowed entryT entryS))
    {fnF fnG : Function}
    (atF : m.sourceProgram "f" = some fnF) (atG : m.sourceProgram "g" = some fnG)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : m.resultRel (.val []) (.val []))
    {t s : Sparse.State} (beforeF : Reserved m t s) :
    AtAll m.targetProgram m.sourceProgram (CallerWorld m.targetProgram m.sourceProgram m.scalarRel) m.resultRel
      (Entry.beforeF m.cell m.call m.argFT m.argGT true) t
      (Entry.beforeF m.cell m.call m.argFS m.argGS false) s := by
  let outer := CallerWorld m.targetProgram m.sourceProgram m.scalarRel
  have gThenCleanup {t s : Sparse.State} (held : Active m t s) :
      AtAll m.targetProgram m.sourceProgram outer m.resultRel m.atGT t m.atGS s := by
    let entry : CallOwnership m m.allowed t s t s :=
      ⟨held, fun _ h => h, Callee.keep_pure _ _ _ t s⟩
    refine resume_lookup_at (gContract t s) atG argsG
      (binder := none) (k := m.restGT) (l := m.restGS)
      (fun h => caller_world (.cleanup ⟨_, _, PhaseScheduler.CleanupPhase.cleanup h.active⟩)) ?_ entry
    intro _ _ _ _ _ returned
    let phase := PhaseScheduler.CleanupPhase.cleanup returned.active
    exact ⟨_, fun n => widen_match (fun h => caller_world (.cleanup h))
      (cleanup_at zero empty (n := n) phase)⟩
  have activate {t s : Sparse.State} (held : Reserved m t s) :
      AtAll m.targetProgram m.sourceProgram outer m.resultRel m.restFT t m.restFS s := by
    obtain ⟨activeT, activeS, stepsT, stepsS, active⟩ :=
      PhaseScheduler.activation_runs outside held.framed held.site
    exact prepend_prefix trace_scheduled trace_scheduled trace_unique
      (fun first second => caller_world (.activating first second active))
      (gThenCleanup active) (activation_trace stepsT rfl rfl) (activation_trace stepsS rfl rfl)
  exact resume_lookup_at fContract atF argsF (binder := none) (k := m.restFT) (l := m.restFS)
    (fun held => caller_world (.reserved held)) (fun _ returned => activate returned) beforeF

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
  caller_tail_at (fContract "f") (fun t s => gContract t s "g") atF atG argsF argsG outside zero empty beforeF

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
      (Entry.Allocation.entryExpr (.pointer loc old) argFS argGS false) s := by
  obtain ⟨block, atFT, atFS, runT, runS, framed, _, _, _, _, site, fresh, keepT, keepS⟩ :=
    Entry.Allocation.init_allocate_retag (programT := target) (programS := source)
      init.related init.wfT init.wfS init.rootT init.rootS init.byte init.bounds argFT argFS argGT argGS
  let m := Entry.Scheduled.model target source allowed scalar args view owners s loc old block argFT argFS argGT argGS
  have before : Reserved m atFT atFS := ⟨⟨framed, fun p h =>
    Entry.public_store_after_entry init.wfT init.wfS fresh keepT keepS (outside p h) (init.writes p h)⟩, site⟩
  have calls : LocalCalls m := contracts block fresh
  obtain ⟨fnF, atF⟩ := calls.f
  obtain ⟨fnG, atG⟩ := calls.g
  have tail := caller_tail_at calls.reserved calls.active atF atG argsF argsG outside zero empty before
  exact prepend_prefix allocation_step allocation_step Entry.Scheduled.primitive_unique
    (fun entryT entryS => caller_world (.entry entryT entryS before)) tail runT runS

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
      (Entry.Allocation.entryExpr (.pointer loc old) argFS argGS false) s := by
  apply literal_entry_with outside zero empty init argsF argsG
  intro block _
  let m := Entry.Scheduled.model target source allowed scalar args view owners s loc old block argFT argFS argGT argGS
  have fContract : LookupRelAt m.targetProgram m.sourceProgram "f" args args (fun _ _ => Reserved m) := by
    intro fnS actual
    obtain ⟨fnT, lookupT, bodies⟩ := tables.related "f" (.inl rfl) fnS actual
    refine ⟨fnT, lookupT, fun v w values => ?_⟩
    exact framed_body (m := m) (phase := .reserved false) Reserved.framed
      (fun held framed kept => ⟨framed, PhaseScheduler.preserve_site held.site kept⟩) (bodies v w values)
  have gContract (entryT entryS : Sparse.State) :
      LookupRelAt m.targetProgram m.sourceProgram "g" args args (fun _ _ => CallOwnership m m.allowed entryT entryS) := by
    intro fnS actual
    obtain ⟨fnT, lookupT, bodies⟩ := tables.related "g" (.inr rfl) fnS actual
    exact ⟨fnT, lookupT, fun v w related => certified_body (bodies v w related)⟩
  exact ⟨tables.f, tables.g, fContract, gContract⟩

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
  literal_entry_at tables.onCalls outside zero empty init argsF argsG

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
