module

public import Silmaril.SSA.RVSDG.NestedTheta.Defs

/-!
# Straight-line scripts of state-threaded imports

Each call takes a state port followed by an ordered value word and returns a
state port of the same sort followed by its result word. The next call consumes
that whole boundary. The dialect supplies the typed import names, and the
interpreter is supplied as a function on those names and their typed operands.
-/

@[expose] public section

namespace Silmaril.SSA.RVSDG.ActionScript

universe u v w x
variable {V S : Type u} {Op : Dialect.{u, v} V S}
variable {state : S} {A B : List V}
variable {value : V → Type w} {snapshot : S → Type w}
variable {M : Type (max u w) → Type x} [Monad M]

/-- The live state is the first port of every boundary. -/
def ports (state : S) (word : List V) : Ports (PortType V S) :=
  .state state :: word.map .value

/-- Finite composition of already typed imports. -/
inductive Script (Op : Dialect.{u, v} V S) (state : S) : List V → List V → Type (max u v) where
  | done {A : List V} : Script Op state A A
  | call {A B C : List V} (op : Op (ports state A) (ports state B))
      (rest : Script Op state B C) : Script Op state A C

/-- Monadic interpretation of each dialect opcode on its typed operand tuple. -/
abbrev Step (Op : Dialect.{u, v} V S) (value : V → Type w) (snapshot : S → Type w)
    (M : Type (max u w) → Type x) :=
  ∀ {ins outs}, Op ins outs →
    Tuple (PortType.Val value snapshot) ins → M (Tuple (PortType.Val value snapshot) outs)

/-- Interpret the script by calling its imports in sequence. -/
def Script.interpret (step : Step Op value snapshot M) :
    {A B : List V} → Script Op state A B → Tuple (PortType.Val value snapshot) (ports state A) →
      M (Tuple (PortType.Val value snapshot) (ports state B))
  | _, _, .done, input => pure input
  | _, _, .call op rest, input => do
    let output ← step op input
    rest.interpret step output

/-- The output signature of each numbered vertex, in script order. -/
def Script.vertexSigs : {A B : List V} → Script Op state A B → List (Ports (PortType V S))
  | _, _, .done => []
  | _, _, .call (B := next) _ rest => ports state next :: rest.vertexSigs

variable {args out : Ports (PortType V S)} {past : List (Ports (PortType V S))}

namespace Lowering

def lastIndex (out : Ports (PortType V S)) :
    (past : List (Ports (PortType V S))) → Fin (past ++ [out]).length
  | [] => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: rest => (lastIndex out rest).succ

def lastPort {t : PortType V S} (port : Port out t) :
    (past : List (Ports (PortType V S))) → Port (past ++ [out])[lastIndex out past] t
  | [] => port
  | _ :: rest => lastPort port rest

def latestWires (out : Ports (PortType V S)) (past : List (Ports (PortType V S))) :
    Wires args (past ++ [out]) out :=
  (NestedTheta.identityPorts out).map fun _ p => .output (lastIndex out past) (lastPort p past)

def entryWires (args : Ports (PortType V S)) : Wires args [] args :=
  (NestedTheta.identityPorts args).map fun _ => .arg

def callNode {ins out : Ports (PortType V S)} (op : Op ins out)
    (wires : Wires args past ins) : Node Op args past out :=
  ⟨ins, .simple op, wires, fun j => j.elim0⟩

end Lowering

open Lowering

/-- Append a suffix using the supplied frontier for its first operands. Each
new vertex supplies the entire frontier of the next vertex or the return. -/
def Script.lowerFrom : {A B : List V} → (script : Script Op state A B) →
    {past : List (Ports (PortType V S))} → Wires args past (ports state A) →
    Graph Op args past script.vertexSigs (ports state B)
  | _, _, .done, _, wires => .region (fun i => i.elim0) (fun i => i.elim0) wires
  | _, _, .call (B := next) op rest, past, wires =>
    (rest.lowerFrom (latestWires (args := args) (ports state next) past)).prepend
      (callNode op wires) (fun j => j.elim0)

/-- Lower to an actual numbered RVSDG region, one simple vertex per call. -/
def Script.lower (script : Script Op state A B) :
    Graph Op (ports state A) [] script.vertexSigs (ports state B) :=
  script.lowerFrom (entryWires (ports state A))

/-- Lift an opcode interpreter to a `ShapeEvaluator`, dispatching γ nodes to their selected arm. -/
def evalShape (step : Step Op value snapshot M) : ShapeEvaluator Op (PortType.Val value snapshot) M
  | _, _, .simple op, _, input => step op input
  | _, _, .gamma _, children, .cons tag payload => children tag.down payload

/-- Run a numbered region using the repository's graph evaluator. With
`Except`, an import fault leaves the evaluator's bind without entering its
continuation. There is no execution bound for these acyclic regions. -/
def runGraph (step : Step Op value snapshot M)
    {args outs : Ports (PortType V S)} {sigs : List (Ports (PortType V S))}
    (graph : Graph Op args [] sigs outs) (input : Tuple (PortType.Val value snapshot) args) :
    M (Tuple (PortType.Val value snapshot) outs) :=
  graph.evalWith (evalShape step) (past := []) input PUnit.unit

end Silmaril.SSA.RVSDG.ActionScript
