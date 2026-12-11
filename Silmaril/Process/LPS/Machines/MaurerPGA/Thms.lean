module

public import Silmaril.Process.LPS.Machines.MaurerPGA.Defs
public import Silmaril.Process.LPS.Machines.MaurerPGA.Example
public import Silmaril.Process.LPS.Equivalence
public import Silmaril.Process.LPS.OmniRun
public import Silmaril.Semantics.Maurer.Thms
import Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Relocation
import Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Transfer
import Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Example

@[expose] public section

namespace Silmaril.Process.LPS.Machines.MaurerPGA

open Silmaril.Semantics
open Silmaril.Elgot.ITree (vis ret diverge)

theorem Placement.address_toNat (p : Placement) (a : Addr) :
    (p.address a).toNat = (p.page a.1).val * 4096 + a.2.val :=
  Proofs.Process.LPS.Machines.MaurerPGA.address_toNat p a

theorem Placement.address_shift (p q : Placement) (a : Addr) :
    (q.address a).toNat + (p.base a.1).toNat = (p.address a).toNat + (q.base a.1).toNat :=
  Proofs.Process.LPS.Machines.MaurerPGA.address_shift p q a

@[simp] theorem Placement.decode_address (p : Placement) (a : Addr) :
    p.decode (p.address a) = some a :=
  Proofs.Process.LPS.Machines.MaurerPGA.decode_address p a

theorem step_relocate (s : State) (q : Placement) :
    step (s.relocate q) = relocateResult s.placement q (step s) :=
  Proofs.Process.LPS.Machines.MaurerPGA.step_relocate s q

@[simp] theorem pending_relocate (s : State) (q : Placement) :
    svcPending (s.relocate q) = svcPending s := rfl

theorem advance_relocate (s : State) (q : Placement) :
    advancePastSvc (s.relocate q) = (advancePastSvc s).relocate q :=
  by cases s with | mk _ _ _ pending => cases pending <;> rfl

@[simp] theorem read_address (s : State) (a : Addr) :
    readByte s (s.placement.address a) = s.logical.bytes a :=
  Proofs.Process.LPS.Machines.MaurerPGA.read_address s a

theorem read_relocate (s : State) (q : Placement) (a : Addr) :
    readByte (s.relocate q) (q.address a) = readByte s (s.placement.address a) :=
  (read_address (s.relocate q) a).trans (read_address s a).symm

theorem writable_relocate (s : State) (q : Placement) (a : Addr) :
    writableByte (s.relocate q) (q.address a) = writableByte s (s.placement.address a) :=
  read_relocate s q a

@[simp] theorem Effect.decode_flatten (p : Placement) (e : Effect) :
    Effect.decode p (e.flatten p) = e :=
  Proofs.Process.LPS.Machines.MaurerPGA.effect_roundtrip p e

theorem apply_relocate (s : State) (q : Placement) (e : Effect) :
    applyEffect (s.relocate q) (e.flatten q) =
      (applyEffect s (e.flatten s.placement)).relocate q :=
  Proofs.Process.LPS.Machines.MaurerPGA.apply_relocate s q e

@[simp] theorem logicalStep_vis (s : Logical) (a : Action) (next : Bool → Thread) :
    logicalStep s (cursorEquiv (vis (.action a) next)) none = actionStep s a next :=
  Proofs.Process.LPS.Machines.MaurerPGA.logicalStep_vis s a next

@[simp] theorem logicalStep_ret (s : Logical) (a : PUnit) :
    logicalStep s (cursorEquiv (ret a)) none = .fault :=
  Proofs.Process.LPS.Machines.MaurerPGA.logicalStep_ret s a

@[simp] theorem logicalStep_diverge (s : Logical) :
    logicalStep s (cursorEquiv diverge) none = .ok (s, cursorEquiv diverge, none, []) :=
  Proofs.Process.LPS.Machines.MaurerPGA.logicalStep_diverge s

/-- Thread equality is preserved by the LPS adapter, which uses the residual
thread as its cursor. This preserves every process judgment. -/
theorem isa_congr {x y : PGA.Seq Action} (h : PGA.extract x = PGA.extract y) :
    maurerPgaIsa x = maurerPgaIsa y := congrArg (isa ∘ cursorEquiv) h

/-- Fusing commuting register operations into one atomic action preserves
the action, its test result, the access report, and all enclosing programs. -/
theorem commute_register_action {first second : Maurer.Op Nat Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (firstFootprint : Maurer.RespectsFootprint first I₁ O₁)
    (secondFootprint : Maurer.RespectsFootprint second I₂ O₂)
    (outputs : Disjoint O₁ O₂) (firstToSecond : Disjoint O₁ I₂)
    (secondToFirst : Disjoint O₂ I₁) (test : Maurer.Test Nat Word) :
    Action.local (.regs (first ∘ second) test) = .local (.regs (second ∘ first) test) :=
  congrArg (fun op => Action.local (.regs op test))
    (Maurer.commute firstFootprint secondFootprint outputs firstToSecond secondToFirst)

/-- Replacing a complete thread by a PGA extraction-equivalent program
preserves the LPS behavior for every image, launch and syscall specification. -/
theorem run_congr {x y : PGA.Seq Action} (h : PGA.extract x = PGA.extract y)
    (spec : Sys SyscallEffect) (refused : RefusalFilter) (image : Image) (limit : Int)
    (entry : ExecEntry) (input : ProcInput) :
    runWith (maurerPgaIsa x) spec refused image limit entry input =
      runWith (maurerPgaIsa y) spec refused image limit entry input :=
  congrArg (fun machine => runWith machine spec refused image limit entry input) (isa_congr h)

theorem behEquiv_congr {x y : PGA.Seq Action} (h : PGA.extract x = PGA.extract y)
    (spec : Sys SyscallEffect) (refused : RefusalFilter) (image : Image) (limit : Int)
    (entry : ExecEntry) (input : ProcInput)
    (safe : ErrorFree (runWith (maurerPgaIsa x) spec refused image limit entry input)) :
    BehEquiv (runWith (maurerPgaIsa x) spec refused image limit entry input)
      (runWith (maurerPgaIsa y) spec refused image limit entry input) :=
  (congrArg (BehEquiv (runWith (maurerPgaIsa x) spec refused image limit entry input))
    (run_congr h spec refused image limit entry input)).mp (.inr ⟨fun _ => Iff.rfl, safe⟩)

/-- Swapping two unconditional register instructions with disjoint footprints
preserves the LPS trace set under any common continuation. Both prefixes
retire with empty access reports and reach the same configuration. -/
theorem commute_traces (entry : Cursor) (segs : List Segment) (spec : Sys SyscallEffect)
    (refused : RefusalFilter) (p : Placement) (s : Logical) (m : Model) (tail : Thread)
    (running : m.halted = none) {first second : Maurer.Op Nat Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (h₁ : Maurer.RespectsFootprint first I₁ O₁) (h₂ : Maurer.RespectsFootprint second I₂ O₂)
    (outputs : Disjoint O₁ O₂) (no₁₂ : Disjoint O₁ I₂) (no₂₁ : Disjoint O₂ I₁) :
    TraceEquiv
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, s, cursorEquiv (registerPrefix first (registerPrefix second tail)), none⟩, m⟩)
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, s, cursorEquiv (registerPrefix second (registerPrefix first tail)), none⟩, m⟩) :=
  Proofs.Process.LPS.Machines.MaurerPGA.commute_traces entry segs spec refused p s m tail
    running h₁ h₂ outputs no₁₂ no₂₁

namespace Example

/-- Every execution of the one-byte write and subsequent Linux exit terminates
with the same complete trace under the ordinary LPS syscall table. -/
theorem exact_run (p : Placement) (m : Model) (running : m.halted = none)
    (noLazy : m.vmLazy = []) (stdout : fdLookup m.fds 1 = some (.channel 1)) :
    Omni.Exec [] (dispatch specTable) noFilter (initial p m)
      (fun tr o => tr = trace m ∧ ¬ Omni.IsError o) :=
  Proofs.Process.LPS.Machines.MaurerPGA.Example.exact_run p m running noLazy stdout

theorem trace_iff (p : Placement) (m : Model) (running : m.halted = none)
    (noLazy : m.vmLazy = []) (stdout : fdLookup m.fds 1 = some (.channel 1)) (tr : List Event) :
    ObsTrace [] (dispatch specTable) noFilter (initial p m) tr ↔ tr <+: trace m :=
  Omni.exec_obs_iff (exact_run p m running noLazy stdout) tr

theorem error_free (p : Placement) (m : Model) (running : m.halted = none)
    (noLazy : m.vmLazy = []) (stdout : fdLookup m.fds 1 = some (.channel 1)) :
    ¬ ReachesError [] (dispatch specTable) noFilter (initial p m) :=
  Omni.exec_no_error ((exact_run p m running noLazy stdout).consequence (fun _ _ h => h.2))

theorem placement_equiv (p q : Placement) (m : Model) (running : m.halted = none)
    (noLazy : m.vmLazy = []) (stdout : fdLookup m.fds 1 = some (.channel 1)) :
    TraceEquiv (ObsTrace [] (dispatch specTable) noFilter (initial p m))
      (ObsTrace [] (dispatch specTable) noFilter (initial q m)) :=
  fun tr => (trace_iff p m running noLazy stdout tr).trans (trace_iff q m running noLazy stdout tr).symm

theorem concrete (p : Placement) (tr : List Event) :
    (ObsTrace [] (dispatch specTable) noFilter (initial p model) tr ↔
      tr <+: [.writeEv 1 65, .exitEv 0 []]) ∧
    ¬ ReachesError [] (dispatch specTable) noFilter (initial p model) :=
  ⟨trace_iff p model rfl rfl rfl tr, error_free p model rfl rfl rfl⟩

end Example

end Silmaril.Process.LPS.Machines.MaurerPGA
