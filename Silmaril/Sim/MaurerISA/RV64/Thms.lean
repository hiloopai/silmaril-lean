module

public import Silmaril.Sim.MaurerISA.RV64.Defs
public import Silmaril.Sim.MaurerISA.Fragment.Thms

/-! Exact execution of base blocks, including PC and all of memory. -/

public section

namespace Silmaril.Sim.MaurerISA.RV64

open Silmaril.RiscV.Ext Silmaril.Machine

theorem run_clocked (n : Nat) (s : MState) :
    (read (isa.clocked.run (List.replicate n ()) (store (.live s)))).live? =
      Execution.run MState.stepOpt n s :=
  isa.run_clocked MState.stepOpt (fun _ => rfl) n s

theorem stops_iff (s t : MState) :
    MState.Stops s t ↔
      ∃ n, read (isa.clocked.run (List.replicate n ()) (store (.live s))) = .halt t .stopped :=
  (isa.reaches_halt MState.stepOpt (fun _ => rfl) s t .stopped rfl).symm

theorem ebreak (s : MState) (tail : List Instr) :
    isa.decoded.run (.ebreak :: tail) (store (.live s)) = store (.halt s .stopped) :=
  isa.run_halt tail s .stopped

variable (m : Silmaril.Process.Memory)

theorem base_step (i : Silmaril.RiscV.Instr) (s : Silmaril.RiscV.State) :
    (isa.fragment base).step (Instr.ofBase i) (start m s) =
      some (start m (Silmaril.RiscV.step i s)) := rfl

theorem base_run (w : List Silmaril.RiscV.Instr) (s : Silmaril.RiscV.State) :
    (isa.fragment base).run (w.map Instr.ofBase) (start m s) =
      some (start m (Block.run Silmaril.RiscV.step w s)) :=
  isa.fragment_block base Instr.ofBase Silmaril.RiscV.step (start m) (base_step m) w s

theorem decoded_base_run (w : List Silmaril.RiscV.Instr) (s : Silmaril.RiscV.State) :
    isa.decoded.run (w.map Instr.ofBase) (start m s) =
      start m (Block.run Silmaril.RiscV.step w s) :=
  isa.decoded_of_fragment base (base_run m w s)

end Silmaril.Sim.MaurerISA.RV64
