module

public import Silmaril.Proofs.Machine.BNIL.Plan

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL.VeIR.Plan

/-- A finite run of block templates. A jump can revisit the same label at a
    different heap. Assembly checks label uniqueness and the SSA namespace. -/
inductive Path (size : Nat) (g : Graph) : String → Heap → List UInt64 → Prop where
  | jump {label dest : String} {exit : Exit} {h h' : Heap} {words : List UInt64}
      (member : (label, exit) ∈ g) (ok : exit.eval size h = .ok (.jump dest h'))
      (rest : Path size g dest h' words) : Path size g label h words
  | ret {label : String} {exit : Exit} {h : Heap} {words : List UInt64}
      (member : (label, exit) ∈ g) (ok : exit.eval size h = .ok (.ret words)) :
      Path size g label h words

end Silmaril.Proofs.Machine.BNIL.Simulation
