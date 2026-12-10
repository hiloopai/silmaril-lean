module

import Silmaril.Calculi.ForspMeta.Thms
import Silmaril.Calculi.ForspMeta.Examples
import Silmaril.Calculi.ForspMeta.Text
meta import Silmaril.Calculi.ForspMeta.Choice
meta import Silmaril.Calculi.ForspMeta.Examples
meta import Silmaril.Calculi.ForspMeta.Text
meta import Silmaril.Calculi.Forsp.Examples

/-! # Executable self-interpretation checks -/

namespace Silmaril.Calculi.ForspMeta.Checks
open Forsp
open Reference (Value)

-- Compare both interpreters with the direct reference evaluator on scalar
-- outputs. The generic profile additionally preserves the entire store.
private def agrees (file : String) (stack : List Value) (output : List Value := []) : Bool :=
  match ForspSyntax.runFile 700 file, Demo.reference 700 file, Text.run 500000 file with
  | .ok (.done a), .ok (some (.done b)), .ok (.done c) =>
    a == b && a.stack == stack && c.stack == stack &&
    a.world.output == output && c.world.output == output && a.world.input == c.world.input
  | _, _, _ => false

#guard agrees Demo.factorial [] [.data 120]
#guard agrees Demo.lexical [.data 2, .data 3, .data 1]
#guard agrees "(6 7 *)" [.data 42]
#guard agrees "('('never) $raw raw car raw cdr car)" [.sym "never", .sym "quote"]
#guard agrees "(^pop $bind 9 'push bind push)" [.data 9]
#guard agrees "(1 $x ^env $snap snap car car snap snap eq)" [.nil, .sym "snap"]
#guard agrees "(7 stack car () $f ^f tag ^f ^f eq)" [.sym "t", .data 4, .data 7, .data 7]
#guard agrees "(read car print) (17) (unused)" [] [.data 17]

#guard match Demo.bindingsOnly 50 Demo.lexical with
  | .ok (some (.done st)) => st.stack == [.data 2, .data 3, .data 1]
  | _ => false

#guard match Demo.bindingsOnly 50 "(6 7 *)" with
  | .ok (some (.error (.unbound "*") st)) => st.stack == [.data 7, .data 6]
  | _ => false

open Demo.Requests in
#guard match interpret Demo.Requests.rules Demo.Requests.handler 40 program with
  | some (.error (.primitive "stop") st) =>
    st.stack == [.data 1, .data 2] && st.world == 2 && lookup "x" st.env == some (.data 1)
  | _ => false

private def viaHost := interpret Reference.rules Reference.handler

#guard match viaHost 4 (Reference.start (.pair (.data 9) (.pair (.sym "print") (.data 8)))) with
  | some (.error .improperCode st) => st.world.output == [.data 9]
  | _ => false

#guard match Demo.reference 20 "((quote) $f f 123)" with
  | .ok (some (.error .missingQuote _)) => true
  | _ => false

-- Each budget must return the exact prefix, including control and saved frames.
#guard (List.range 20).all fun n =>
  let c := Reference.start Examples.omega
  viaHost n c == some (run Reference.rules Reference.handler n c)

#guard match viaHost 606 (Reference.start (Examples.factorial 5)) with
  | some (.more c) => match viaHost 1 c with
    | some (.done st) => st.stack.isEmpty && st.world.output == [.data 120]
    | _ => false
  | _ => false

-- Interpret the generic interpreter, then decode twice.
#guard
  let c := Reference.start (Obj.list [.data 42])
  (interpret rules (handler Reference.rules Reference.handler) (budget 2) (start 2 c)).bind
    decode == viaHost 2 c

-- The text program itself is a valid guest of the very same text program.
#guard match Text.run 20000000 (Text.source ++ "\n(42 print)") with
  | .ok (.done st) => st.stack.isEmpty && st.world.output == [.data 42]
  | _ => false

/-! ## Branching and blocked requests -/

open Choice in
#guard interpretAll lang (replies true) 2 program == [success 0, refused]

open Choice in
#guard interpretAll lang (replies true) 3 program == [success 1, refused]

-- The budget can end before a blocked request. Trying to take that
-- transition removes the path entirely.
open Choice in
#guard interpretAll lang (replies false) 1 program ==
  [.more ⟨.force (.prim ()) .nil, program.store, []⟩]

open Choice in
#guard interpretAll lang (replies false) 2 program == []

-- Repeating the same request with the same store can give a different
-- reply. The middle outcome requires force followed by next.
open Choice in
#guard
  let again : Replies String Nat Unit Nat := fun _ st => [(.force (.prim ()), st), (.next, st)]
  interpretAll lang again 3 program ==
    [.more ⟨.force (.prim ()) .nil, program.store, []⟩,
     .more ⟨.code .nil, program.store, []⟩, .done program.store]

end Silmaril.Calculi.ForspMeta.Checks
