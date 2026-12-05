module

public import Silmaril.Process.MaurerITree.Defs

@[expose] public section

namespace Silmaril.Process.MaurerITree.Example

open Silmaril.Semantics

def machine : Machine Unit Bool Unit Unit :=
  ⟨fun _ _ _ => true, fun _ s => s ()⟩

def request : AbstractIO.Request := .write 1 [65]

def code : PGA.Seq (Action Unit Unit AbstractIO.signature) :=
  .finite [.basic (.local (.inl ())), .posTest (.local (.inr ())),
    .basic (.call request (fun reply => reply.isOk)), .halt]

def before : AbstractIO.Store where
  fds := fun fd => if fd = 1 then some (.file 0) else none
  descriptions := fun id => if id = 0 then some ⟨0, 0, false, true⟩ else none
  files := fun id => if id = 0 then some [] else none

def after : AbstractIO.Store := (AbstractIO.step 0 before request).2

def observation : AbstractIO.Observation := ⟨request, .ok 1⟩

end Silmaril.Process.MaurerITree.Example
