module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.ProjectionThms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection

def a : Node := { origin := 0, addr := 10, size := 3, ins := [10,11,12] }
def b : Node := { origin := 1, addr := 12, size := 1, ins := [12] }
def p := fresh a 2 0 [10,11]
def input : CFG := { nodes := [a,b] }
def output : CFG :=
  { nodes := [b,p], edges := [((p,b),boring p)], replacements := [(a,p)], normalized := true }

def tailBlock := Normalize.boring 12 [] [.mark 12 1 0] 20
def whole := Normalize.boring 10 []
  ([.mark 10 1 0, .mark 11 1 0, Normalize.sync 12] ++ tailBlock.statements) 20
def src := [whole,tailBlock]
def dst := [Normalize.shorten whole 12,tailBlock]

set_option maxRecDepth 8192 in
theorem splitCheck : certify 0 1 input src = some (output,dst) := by rfl

def x : Node := { origin := 2, addr := 30, size := 10 }
def y : Node := { origin := 3, addr := 35, size := 9 }
def z : Node := { origin := 4, addr := 41, size := 8 }
def chain : CFG := { nodes := [a,b,x,y,z] }

set_option maxRecDepth 8192 in
theorem residual :
    (Graph.normalize chain 2).toOption.map (fun h =>
      (h.normalized,h.nodes,h.replacements.length)) =
      some (true,[b,y,z,p,fresh x 5 0 []],2) ∧
    y.addr < z.addr ∧ z.addr < y.key.1 ∧ y.key.1 ≠ z.key.1 := by
  exact ⟨by rfl, by decide⟩

#print axioms sound
#print axioms disjoint
#print axioms result_iff
#print axioms splitCheck
#print axioms residual

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
