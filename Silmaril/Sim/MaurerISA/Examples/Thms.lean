module

public import Silmaril.Sim.MaurerISA.Examples.Defs
public import Silmaril.Sim.MaurerISA.RV64.Thms
public import Silmaril.Sim.MaurerISA.X64.Thms
import Silmaril.Proofs.Sim.MaurerISA.Examples

/-! Compute 42 under every refinement of the register mask. Then discharge
the fetch conditions for the actual code images. -/

public section

namespace Silmaril.Sim.MaurerISA

open Silmaril.Semantics.MaurerWP

namespace RV64.Example

open Silmaril.RiscV

theorem refined (m : Silmaril.Process.Memory) (s : State)
    {n : Model Ext.Instr (Memory Ext.MState Ext.Outcome)}
    (h : Submodel (isa.fragment base).step n) :
    wp n word (fun v => answer v = some 42#64) (start m s) :=
  h.wp ⟨_, base_run m code s, congrArg some (Proofs.rv_answer s)⟩

theorem decoded (m : Silmaril.Process.Memory) (s : State) :
    answer (isa.decoded.run word (start m s)) = some 42#64 :=
  (wp_machine isa.decoded word _ _).mp (refined m s (isa.fragment_submodel base))

theorem fetches : isa.Fetches word (.live initial) := Proofs.rv_fetches

theorem clocked : answer (isa.clocked.run [(), ()] (store (.live initial))) = some 42#64 :=
  (congrArg answer (isa.run_of_fetches word (store (.live initial)) fetches)).trans
    (decoded initial.memory initial.core)

end RV64.Example

namespace X64.Example

open Silmaril.X86

variable (exit : Word)

theorem refined (m : Silmaril.Process.Memory) (s : State)
    {n : Model Ext.Instr (Memory MState Ext.Outcome)}
    (h : Submodel ((isa exit).fragment base).step n) :
    wp n word (fun v => answer v = some 42#64) (start m s) :=
  h.wp ⟨_, base_run exit m code s, congrArg some (Proofs.x_answer s)⟩

theorem decoded (m : Silmaril.Process.Memory) (s : State) :
    answer ((isa exit).decoded.run word (start m s)) = some 42#64 :=
  (wp_machine (isa exit).decoded word _ _).mp
    (refined exit m s ((isa exit).fragment_submodel base))

theorem fetches : (isa exit).Fetches word (.live initial) := Proofs.x_fetches exit

theorem clocked :
    answer ((isa exit).clocked.run [(), ()] (store (.live initial))) = some 42#64 :=
  (congrArg answer ((isa exit).run_of_fetches word (store (.live initial)) (fetches exit))).trans
    (decoded exit initial.memory initial.core)

end X64.Example
end Silmaril.Sim.MaurerISA
