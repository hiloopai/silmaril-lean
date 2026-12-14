module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Graph.Core

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph

public theorem link (g : CFG) (s n p : Node) (others : List Node) :
    ∃ l, get (rewire g s n p others).edges (p,s) = some l ∧
      l.kind = (boring p).kind ∧ l.ins = (boring p).ins :=
  Proofs.link g s n p others

public theorem removed (g : CFG) (s n p : Node) (others : List Node)
    (hn : n ∈ others) (hp : p ≠ n) (hs : s ≠ n) :
    ∀ e ∈ (rewire g s n p others).edges, e.1.1 ≠ n ∧ e.1.2 ≠ n :=
  Proofs.removed g s n p others hn hp hs

public theorem partition (s n : Node) (ins : List Nat)
    (h : n.addr < s.addr) (he : n.key = s.key) :
    let p := fresh n (s.addr - n.addr) s.ctx ins
    p.key = (s.addr,n.ctx) ∧ 0 < p.size ∧ p.size + s.size = n.size := by
  simp only [fresh, Node.key, Prod.mk.injEq] at *
  omega

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph
