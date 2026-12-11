module

public import Silmaril.Process.LPS.Machines.MaurerPGA.Defs
public import Silmaril.Process.LPS.Run

@[expose] public section

namespace Silmaril.Process.LPS.Machines.MaurerPGA.Example

open Silmaril.Semantics

def buffer : Addr := (.buffer, 0)

def write : Trap where
  number := 64
  args i := match i.val with
    | 0 => .value (.imm 1)
    | 1 => .addr buffer
    | 2 => .value (.imm 1)
    | _ => .value (.imm 0)

def exit : Trap := ⟨94, fun _ => .value (.imm 0)⟩

def code : PGA.Seq Action :=
  .finite [.basic (.local (.store ⟨.buffer, .imm 0⟩ (.imm 65))),
    .basic (.trap write), .basic (.trap exit), .halt]

/-- A concrete kernel fixture with stdout and an empty filesystem and VM ledger. -/
def model : Model :=
  mkModel [(1, .channel 1)] ⟨[], [], [], 0, 0, 0, 0, 0⟩ InputStream.eof [] none none none

noncomputable def initial (p : Placement) (m : Model) : Config (maurerPgaIsa code) :=
  ⟨start (cursorEquiv (PGA.extract code)) p (fun _ => some 0), m⟩

def trace (m : Model) : List Event := [.writeEv 1 65, .exitEv 0 m.fs]

end Silmaril.Process.LPS.Machines.MaurerPGA.Example
