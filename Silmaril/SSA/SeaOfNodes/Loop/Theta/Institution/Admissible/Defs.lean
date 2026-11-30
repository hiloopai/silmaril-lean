module

public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Defs

/-! Local model laws for the existing pure single-loop θ lowering. The value
sorts, Boolean predicate and empty state alphabet are fixed. Capture and latch
profiles are ordered typed lists and opcode maps preserve them. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible

open Diamond (Dataflow Ty Val ValueSort sortValue dataPorts)
open RVSDG (Origin Tuple extend)

universe u v w

variable {Data : Type u} {P : Diamond.Institution.Signature.{u, v} Data}

/-- Present the RVSDG opcode interpreter on the fixed native carriers. -/
abbrev Run (P : Diamond.Institution.Signature.{u, v} Data) (value : Data → Type w) :=
  {ins outs : List (Ty Data)} → (target P).op ins outs →
    Tuple (Val value) ins → Tuple (Val value) outs

def primitives {value : Data → Type w} (run : Run P value) : Diamond.Model.{u, v, w} P.op where
  value := value
  run op input := (run (.pure op) input).get .head

/-- Readback evaluates the stored header in the stopped carrier and reads the selected wire. -/
abbrev ReadExitLaw {value : Data → Type w} (run : Run P value) : Prop :=
  ∀ {args : List (Ty Data)} {sigs : List (List (Ty Data))} {out : ValueSort Data}
    (header : Dataflow P.op args [] sigs) (result : Origin args (extend [] sigs) (.value out))
    (input : Tuple (Val value) args),
    run (.readExit header result) input =
      .cons (Diamond.read (primitives run) result input (header.eval (primitives run) input PUnit.unit)) .nil

/-- Admit a target interpreter by its two structural opcode laws. On exit,
the router keeps the current carrier. On restart it keeps the original
captures and installs the next latch tuple. -/
structure Model (P : Diamond.Institution.Signature.{u, v} Data) where
  value : Data → Type w
  run : Run P value
  route (inputs carried : List (ValueSort Data)) (flag : ULift.{w} Bool)
      (payload : Tuple (Val value) (headerPorts inputs carried ++ dataPorts carried)) :
    run (.route inputs carried) (.cons flag payload) =
      let (current, next) := splitTuple (headerPorts inputs carried) payload
      if flag.down then
        .cons ⟨1⟩ (appendTuple next (splitTuple (dataPorts inputs) current).1)
      else .cons ⟨0⟩ current
  readExit : ReadExitLaw run

def Model.runtime (m : Model.{u, v, w} P) : RVSDG.Model.{u, max u v, w} (target P).op where
  value := sortValue m.value
  state := fun s => nomatch s
  run := m.run

/-- Recover the native model by projecting each pure opcode's singleton result. -/
def Model.extract (m : Model.{u, v, w} P) : Diamond.Model.{u, v, w} P.op := primitives m.run

end Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible
