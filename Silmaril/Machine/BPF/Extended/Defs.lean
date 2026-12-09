module

public import Silmaril.Machine.BPF.Extended.Execution

/-! Bytecode entry points use the ISA decoder for the whole stream.
Malformed records and disabled families reject before the first step. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K H' K' σ : Type}

def runBytes (cfg : Config) (profile : Profile) (features : Features) (bs : List Byte)
    (d : Driver Imm KfuncId σ) (fuel : Nat) (s : State σ) : RunResult σ :=
  match fromBytes cfg.host profile features bs with
  | none => .stop (.fault (.rejected .encoding)) s
  | some p => run cfg p d fuel s

def RunBytes (cfg : Config) (profile : Profile) (features : Features) (bs : List Byte)
    (env : Environment Imm KfuncId σ) (fuel : Nat) (s : State σ) (r : RunResult σ) : Prop :=
  match fromBytes cfg.host profile features bs with
  | none => r = .stop (.fault (.rejected .encoding)) s
  | some p => Run cfg p env fuel s r

/-- Interpret symbolic identifiers through a pair of platform bindings. -/
def Request.map (h : H → H') (k : K → K') (req : Request H K σ) : Request H' K' σ :=
  ⟨req.target.map h k, req.args, req.world⟩

def Driver.pull (h : H → H') (k : K → K') (d : Driver H' K' σ) : Driver H K σ :=
  fun n req => d n (req.map h k)

def Environment.pull (h : H → H') (k : K → K') (env : Environment H' K' σ) :
    Environment H K σ :=
  fun req => env (req.map h k)

end Silmaril.Machine.BPF.Extended
