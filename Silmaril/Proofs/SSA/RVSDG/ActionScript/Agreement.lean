module

public import Silmaril.SSA.RVSDG.ActionScript.Defs

public section

namespace Silmaril.SSA.RVSDG.ActionScript.Proofs

open Lowering

universe u v w x
variable {V S : Type u} {Op : Dialect.{u, v} V S}
variable {F : PortType V S → Type w} {M : Type (max u w) → Type x} [Monad M]
variable {args head outs : Ports (PortType V S)} {past sigs : List (Ports (PortType V S))}

private theorem map_map {Ty : Type u} {F : Ty → Type v} {G : Ty → Type w}
    {H : Ty → Type x} {ts : Ports Ty} (tuple : Tuple F ts)
    (f : ∀ t, F t → G t) (g : ∀ t, G t → H t) :
    (tuple.map f).map g = tuple.map (fun t item => g t (f t item)) := by
  induction tuple with
  | nil => rfl
  | cons _ _ ih => simp only [Tuple.map, ih]

private theorem read_positions {Ty : Type u} {F : Ty → Type w} {ts : Ports Ty}
    (tuple : Tuple F ts) (read : ∀ t, Port ts t → F t)
    (h : ∀ t (p : Port ts t), read t p = tuple.get p) :
    (NestedTheta.identityPorts ts).map read = tuple := by
  induction tuple with
  | nil => rfl
  | cons _ _ ih =>
    simp only [NestedTheta.identityPorts, Tuple.map, map_map]
    rw [h _ .head, ih (fun t p => read t (.tail p)) (fun t p => h t (.tail p))]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem read_entry (input : Tuple F args) :
    (entryWires args).read (past := []) input PUnit.unit = input := by
  unfold entryWires Wires.read
  rw [map_map]
  exact read_positions input _ (fun _ _ => rfl)

private theorem read_lastPort {t : PortType V S} (port : Port head t)
    (past : List (Ports (PortType V S))) (locals : Locals F past) (output : Tuple F head) :
    ((locals.snoc output).get (lastIndex head past)).get (lastPort port past) =
      output.get port := by
  induction past with
  | nil => rfl
  | cons _ _ ih => exact ih locals.2

private theorem read_latest (entry : Tuple F args) (locals : Locals F past) (output : Tuple F head) :
    (latestWires (args := args) head past).read entry (locals.snoc output) = output := by
  rw [latestWires, Wires.read, map_map]
  exact read_positions output _ (fun _ p => read_lastPort p past locals output)

private theorem eval_prepend (eval : ShapeEvaluator Op F M)
    (graph : Graph Op args (past ++ [head]) sigs outs) (node : Node Op args past head)
    (children : Children (Graph Op) node) (entry : Tuple F args) (locals : Locals F past) :
    (graph.prepend node children).evalWith eval entry locals = (do
      let output ← eval node.shape (fun i input => (children i).evalWith eval (past := []) input PUnit.unit)
        (node.inputs.read entry locals)
      graph.evalWith eval entry (locals.snoc output)) := by
  cases graph
  rfl

variable {value : V → Type w} {snapshot : S → Type w} {state : S} {A B : List V}

local notation "Val" => PortType.Val value snapshot

set_option backward.isDefEq.respectTransparency false in
private theorem eval_lowerFrom (step : ∀ {ins outs}, Op ins outs → Tuple Val ins → M (Tuple Val outs))
    (script : Script Op state A B) (entry : Tuple Val args) (locals : Locals Val past)
    (wires : Wires args past (ports state A)) :
    (script.lowerFrom wires).evalWith (evalShape step) entry locals =
      script.interpret step (wires.read entry locals) := by
  induction script generalizing past with
  | done => rfl
  | call op rest ih =>
    rw [Script.lowerFrom, eval_prepend, Script.interpret]
    change (step op (wires.read entry locals) >>= _) = (step op (wires.read entry locals) >>= _)
    congr 1
    funext output
    rw [ih, read_latest]

set_option backward.isDefEq.respectTransparency false in
theorem run_lower (step : ∀ {ins outs}, Op ins outs → Tuple Val ins → M (Tuple Val outs))
    (script : Script Op state A B) (input : Tuple Val (ports state A)) :
    runGraph step script.lower input = script.interpret step input := by
  rw [runGraph, Script.lower, eval_lowerFrom, read_entry]

end Silmaril.SSA.RVSDG.ActionScript.Proofs
