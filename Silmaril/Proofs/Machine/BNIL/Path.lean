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

/-- A path using at most the indicated number of template blocks. The final
    block contributes one, and the separate LLVM entry block is not included. -/
inductive BPath (size : Nat) (g : Graph) : String → Heap → List UInt64 → Nat → Prop where
  | jump {label dest : String} {exit : Exit} {h h' : Heap} {words : List UInt64} {n : Nat}
      (member : (label, exit) ∈ g) (ok : exit.eval size h = .ok (.jump dest h'))
      (rest : BPath size g dest h' words n) : BPath size g label h words (n + 1)
  | ret {label : String} {exit : Exit} {h : Heap} {words : List UInt64}
      (member : (label, exit) ∈ g) (ok : exit.eval size h = .ok (.ret words)) :
      BPath size g label h words 1
  | mono {label : String} {h : Heap} {words : List UInt64} {n n' : Nat}
      (path : BPath size g label h words n) (le : n ≤ n') : BPath size g label h words n'

variable {size n : Nat} {g : Graph} {label : String} {h : Heap} {words : List UInt64}

theorem BPath.toPath (path : BPath size g label h words n) : Path size g label h words := by
  induction path with
  | jump member ok _ ih => exact .jump member ok ih
  | ret member ok => exact .ret member ok
  | mono _ _ ih => exact ih

theorem Path.bounded (path : Path size g label h words) : ∃ n, BPath size g label h words n := by
  induction path with
  | jump member ok _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .jump member ok rest⟩
  | ret member ok => exact ⟨1, .ret member ok⟩

end Silmaril.Proofs.Machine.BNIL.Simulation
