module

public import Silmaril.Process.AbstractIO.Defs
public import Silmaril.Semantics.Maurer.Defs
public import Silmaril.Semantics.PGA.Thms

/-! A logical Maurer store and an independent typed OS service share one
schedule. OS requests carry values such as bytes and file descriptors. -/

@[expose] public section

namespace Silmaril.Process.MaurerITree

open TypedSyscall (Signature Kernel Completion)
open Silmaril.Semantics
open Silmaril.Elgot.ITree

def SumSig (left right : Signature) : Signature where
  Request := left.Request ⊕ right.Request
  Response
    | .inl req => left.Response req
    | .inr req => right.Response req

def mapStore {R S T : Type} (f : S → T) : Completion R S → Completion R T
  | .returned r s => .returned r (f s)
  | .exited n s => .exited n (f s)

def sumKernel {left right : Signature} {S T L R : Type}
    (kl : Kernel left S L) (kr : Kernel right T R) :
    Kernel (SumSig left right) (S × T) (L ⊕ R)
  | .inl req, (s, t), .inl l, after =>
    ∃ done, kl req s l done ∧ after = mapStore (·, t) done
  | .inr req, (s, t), .inr r, after =>
    ∃ done, kr req t r done ∧ after = mapStore (s, ·) done
  | .inl _, _, .inr _, _ | .inr _, _, .inl _, _ => False

/-- An instruction name denotes one total Maurer operation or test. -/
structure Machine (M B OpName TestName : Type) where
  op : OpName → Maurer.Op M B
  test : TestName → Maurer.Test M B

def signature (OpName TestName : Type) : Signature := ⟨OpName ⊕ TestName, fun _ => Bool⟩

variable {M M' B OpName TestName : Type} {os : Signature}

def Machine.step (machine : Machine M B OpName TestName)
    (cmd : (signature OpName TestName).Request) (s : Maurer.State M B) :
    Bool × Maurer.State M B :=
  match cmd with
  | .inl op => (true, machine.op op s)
  | .inr test => (machine.test test s, s)

def Machine.kernel (machine : Machine M B OpName TestName) :
    Kernel (signature OpName TestName) (Maurer.State M B) Unit :=
  fun req s _ after => after = .returned (machine.step req s).1 (machine.step req s).2

def Machine.reindex (machine : Machine M B OpName TestName) (e : M ≃ M') :
    Machine M' B OpName TestName where
  op := Maurer.reindexOp e ∘ machine.op
  test := Maurer.reindexTest e ∘ machine.test

def storeEquiv (e : M ≃ M') (B : Type) : Maurer.State M B ≃ Maurer.State M' B :=
  e.arrowCongr (Equiv.refl B)

/-- Both non-returning OS calls and typed returning calls can appear in PGA.
The projection specifies the truth value used by positive and negative tests. -/
inductive Action (OpName TestName : Type) (os : Signature) where
  | local (cmd : OpName ⊕ TestName)
  | call (req : os.Request) (reply : os.Response req → Bool)

abbrev Service (OpName TestName : Type) (os : Signature) :=
  SumSig (signature OpName TestName) os

def localEvent (os : Signature) (req : OpName ⊕ TestName) :
    ITreeTrace.Event (Service OpName TestName os) Bool :=
  .call (sig := Service OpName TestName os) (Sum.inl req)

def osEvent (OpName TestName : Type) (req : os.Request) :
    ITreeTrace.Event (Service OpName TestName os) (os.Response req) :=
  .call (sig := Service OpName TestName os) (Sum.inr req)

def handleAction : Interpret.Handler (PGA.BoolEvent (Action OpName TestName os))
    (ITreeTrace.Program (Service OpName TestName os))
  | _, .action (.local cmd) => trigger (localEvent os cmd)
  | _, .action (.call req reply) => trigger (osEvent OpName TestName req) >>= pure ∘ reply

noncomputable def lower
    (prog : PGA.Seq (Action OpName TestName os)) :
    ITreeTrace.Program (Service OpName TestName os) PUnit :=
  Interpret.fold handleAction (PGA.extract prog)

/-- Internal instructions have no observation in the projected OS trace. -/
def osTrace {Label : Type} (trace : List (Unit ⊕ Label)) : List Label :=
  trace.filterMap fun
    | .inl _ => none
    | .inr label => some label

/-- The OS-visible run of a pool under a given schedule. Internal actions
still consume schedule choices and may affect later branches. -/
def Observes {S T Label Tid A : Type} [DecidableEq Tid]
    {left right : Signature} (kernel : Kernel (SumSig left right) (S × T) (Unit ⊕ Label))
    (schedule : List Tid) (pool : ITreeTrace.Pool (SumSig left right) Tid A)
    (before : S × T) (trace : List Label) (stop : ITreeTrace.End (SumSig left right) Tid A)
    (after : S × T) : Prop :=
  ∃ labels, ITreeTrace.Flatten kernel (fun _ label => label) schedule pool before labels stop after ∧
    osTrace labels = trace

end Silmaril.Process.MaurerITree
