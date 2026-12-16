module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Litmus

/-! # Concrete counterexamples to observing the fill as one atomic transition -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus

open Silmaril.X86.MemoryModel.Tso

theorem tso_mixed : exposed Control.tso (xembed zero) (xembed done) :=
  Proofs.tso_mixed

theorem ra_mixed : ∃ u, exposed RA.handler (RA.initial zero) u ∧ RA.finalMem u = done :=
  Proofs.ra_mixed

theorem endpoints : readMem zero 1 2 = some [0,0] ∧ readMem done 1 2 = some [1,1] := by decide

theorem peer_not_away {R : Region} (cover : Covers R fill) :
    ¬ Away R (.load true 1 [1,0]) :=
  fun away => away 1 (cover.dst 0 (by decide)) (by decide)

/-- The counterexample executes the actual loop if the protection set is empty. -/
theorem exposed_run {S : Type} {H : Handler Bool S} {env : S → S → Prop} {s u : S}
    (h : exposed H s u) : Run H (Gap H env (fun _ => False) false) false fill s u :=
  Proofs.exposed_run h

/-- A disjoint peer store between the loop's two stores survives, too. -/
theorem tso_framed : TsoRun (RA.InSpan 1 2) false fill (xembed zero) (xembed framed) :=
  Proofs.tso_framed

theorem ra_framed : ∃ u, RaRun (RA.InSpan 1 2) false fill (RA.initial zero) u ∧
    RA.finalMem u = framed :=
  of_tso tso_framed (fun _ => rfl)

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus
