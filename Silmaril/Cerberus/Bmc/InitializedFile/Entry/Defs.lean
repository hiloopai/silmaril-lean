module

public import Silmaril.Cerberus.Bmc.InitializedFile.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
public import Silmaril.Cerberus.Bmc.InitializedThreads.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedFile.Entry

open Core Core.Dynamics InitializedPointers

variable {σ a : Type} {M : MemoryModel} {file : File M BaseType a} {fn : Sym}
  {keys : CoreDirectData.InputKeys} {observe : Observations}

/-- Reify the observed parameter-create pointer. This constructs a value,
not a memory state or a proof that this allocation exists. -/
def argument (out : Compiled σ file fn keys observe) : Val :=
  .object (.pointer (.allocated (out.profile.row.pointer.1 : Int) out.profile.row.pointer.2.index))

/-- Bind precisely the selected formal. A prior binding at the same symbol
key (even a different description) is deliberately shadowed. -/
def environment (out : Compiled σ file fn keys observe) (ambient : Env) : Env :=
  extendEnv [(out.source.binder, argument out)] ambient

/-- Project all actual ordinary pointer operands in the extended environment,
without an activity filter. Only the parameter is filled by the wrapper. -/
def project (out : Compiled σ file fn keys observe) (ambient : Env) (target : TargetInt) :
    Option (Projection out.profile (InitializedPointerEnv.snapshot (environment out ambient)) target) :=
  InitializedPointerEnv.project out.profile (environment out ambient) target

structure Prepared (σ : Type) (file : File M BaseType a) (fn : Sym)
    (keys : CoreDirectData.InputKeys) (observe : Observations) (ambient : Env) (target : TargetInt) where
  compiled : Compiled σ file fn keys observe
  selected : compile σ file fn keys observe = some compiled
  pointers : Projection compiled.profile (InitializedPointerEnv.snapshot (environment compiled ambient)) target
  projected : project compiled ambient target = some pointers

/-- Selection, strict body compilation, singleton binding and pointer
projection, in that order. No script is emitted before the location check. -/
def prepare (σ : Type) (file : File M BaseType a) (fn : Sym)
    (keys : CoreDirectData.InputKeys) (observe : Observations) (ambient : Env) (target : TargetInt) :
    Option (Prepared σ file fn keys observe ambient target) :=
  match hs : compile σ file fn keys observe with
  | none => none
  | some out =>
    match hp : project out ambient target with
    | none => none
    | some c => some ⟨out, hs, c, hp⟩

def Prepared.script {ambient : Env} {target : TargetInt}
    (entry : Prepared σ file fn keys observe ambient target) (v : σ)
    (flags : InitializedThreads.Flags entry.compiled.profile) : Option Silmaril.Logic.Smt.Script :=
  InitializedThreads.script entry.pointers v flags

end Silmaril.Cerberus.Bmc.InitializedFile.Entry
