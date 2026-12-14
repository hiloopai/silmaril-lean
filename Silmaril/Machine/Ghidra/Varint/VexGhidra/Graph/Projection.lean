module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Thms

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
open Vex
open Raw (Block)

def imarks (b : Block) : List Nat :=
  b.statements.filterMap fun st => match st with
    | .mark a .. => some a
    | _ => none

def matchesNode (ctx : Nat) (n : Node) (b : Block) : Prop :=
  n.sim = false ∧ n.ctx = ctx ∧ n.addr = b.address ∧
    Normalize.stop b = some n.key.1 ∧ n.ins = imarks b

instance (ctx n b) : Decidable (matchesNode ctx n b) := by
  unfold matchesNode
  infer_instance

/-- Both directions, independent of insertion order. -/
def spans (ctx : Nat) (g : CFG) (bs : List Block) : Prop :=
  (g.nodes.map Node.addr).Nodup ∧
  (∀ n ∈ g.nodes, ∃ b ∈ bs, matchesNode ctx n b) ∧
  (∀ b ∈ bs, ∃ n ∈ g.nodes, matchesNode ctx n b)

instance (ctx g bs) : Decidable (spans ctx g bs) := by
  unfold spans
  infer_instance

/-- Require the final cut edge for every changed span, including after repeated cuts. -/
def linked (g : CFG) (b : Block) (p s : Node) : Prop :=
  p.addr = b.address ∧ s.addr = p.key.1 ∧
  b.jumpKind = "Ijk_Boring" ∧ b.next = .const 64 s.addr ∧
  (get g.edges (p,s)).map (fun l => (l.kind,l.ins)) =
    some ((boring p).kind,(boring p).ins)

instance (g b p s) : Decidable (linked g b p s) := by
  letI := Normalize.exprEq
  unfold linked
  infer_instance

def links (g : CFG) (src dst : List Block) : Prop :=
  ∀ b ∈ dst, (∃ a ∈ src, a.address = b.address ∧ Normalize.stop a = Normalize.stop b) ∨
     ∃ p ∈ g.nodes, ∃ s ∈ g.nodes, linked g b p s

instance (g src dst) : Decidable (links g src dst) := by
  unfold links
  infer_instance

def agrees (ctx : Nat) (g h : CFG) (src dst : List Block) : Prop :=
  spans ctx g src ∧ spans ctx h dst ∧ links h src dst ∧
    Normalize.checkRounds src.length src = true

instance (ctx g h src dst) : Decidable (agrees ctx g h src dst) := by
  unfold agrees
  infer_instance

def certify (ctx fuel : Nat) (g : CFG) (src : List Block) : Option (CFG × List Block) :=
  match Graph.normalize g fuel, Normalize.normalize src with
  | .ok h, some dst => if agrees ctx g h src dst then some (h,dst) else none
  | _, _ => none

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
