module

import Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Thms
meta import Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Defs

namespace Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Tests

open Silmaril.Cerberus Core.Dynamics

private def file : Program := ⟨none, .normal, ∅, ∅, ∅, [], ∅, ∅, ∅, ∅, ∅⟩
private def valueSym : Sym := ⟨⟨[]⟩, 2, .id "definition"⟩
private def valueRef : Sym := ⟨⟨[]⟩, 2, .id "use"⟩
private def ptr : TypedPure := .mk [] (.object .pointer) (.sym ⟨⟨[]⟩, 3, .none⟩)
private def intType : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def ty : TypedPure := .mk [] .ctype (.val (.ctype intType))
private def literal (n : Int) : TypedPure := .mk [] (.loaded .integer) (.val (.loaded (.specified (.integer n))))
private def symbol : TypedPure := .mk [] (.loaded .integer) (.sym valueRef)
private def store (rhs : TypedPure) : StoreSyntax Unit := .mk .pos (.mk .unknown () (.store false ty ptr rhs .na))
private def load : StoreSyntax Unit := .mk .pos (.mk .unknown () (.load ty ptr .na))
private def use (v : Val) : Env := (∅ : Env).insert valueSym v

-- Store a literal, store a bound symbol, then load. Vertex order is occurrence
-- order; the IDs are supplied and deliberately not in that order.
private def unitPat : Core.Pattern Sym := .mk [] (.base (none, .unit))
private def body : Body Unit := .mk [] (.sseq unitPat (.mk [] (.action (store (literal (-17)))))
  (.mk [] (.sseq unitPat (.mk [] (.action (store symbol))) (.mk [] (.action load)))))
private def idsOf : CoreActionMetadata.Ids
  | [0] => some 22
  | [1, 0] => some 9
  | [1, 1] => some 30
  | _ => none

-- A snapshot whose writes are the Core-evaluated payloads; the read payload and
-- spans are supplied test inputs.
private def snapshot (g : CoreActionMetadata.Generated Unit) (env : Env) (readValue : Int) :
    LoadedValues.Snapshot (Preexec.ids g.preexec).length Unit :=
  ⟨fun _ => ⟨⟨0⟩, ⟨0⟩⟩,
   fun v => if v.val = 2 then some ⟨.specified readValue, ⟨-128, 127⟩⟩ else none,
   fun v => write file (fun _ => env) body g v⟩

-- Per vertex: entry ID, evaluated store value, `wholeWriteUnspecified`, and
-- `readEqIndexed` with the load (vertex 2) as the read.
private def observe (env : Env) (readValue : Int) : Option (List (Nat × Option Int × Bool × Bool)) := do
  let g ← CoreActionMetadata.generate (σ := Unit) (fun _ => none) idsOf body ⟨[], [], []⟩
  let d := snapshot g env readValue
  if h : 2 < (Preexec.ids g.preexec).length then
    let r : PreexecCat.Vertex g.preexec := ⟨2, h⟩
    return (Cat.vertices _).map fun v =>
      ((g.entry v).id, value file (fun _ => env) body g v, d.facts.wholeWriteUnspecified v,
        d.facts.readEqIndexed r v)
  else none

#guard observe (use (.loaded (.specified (.integer 63)))) 63 ==
  some [(22, some (-17), false, false), (9, some 63, false, true), (30, none, false, false)]
#guard observe (use (.loaded (.specified (.integer 63)))) (-17) ==
  some [(22, some (-17), false, true), (9, some 63, false, false), (30, none, false, false)]
-- An unspecified bound value is not evaluated to a payload: no write is produced.
#guard observe (use (.loaded (.unspecified intType))) 63 ==
  some [(22, some (-17), false, false), (9, none, false, false), (30, none, false, false)]

end Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Tests
