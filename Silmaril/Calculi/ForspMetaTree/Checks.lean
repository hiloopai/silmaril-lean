module

import Silmaril.Calculi.ForspMetaTree.Examples
meta import Silmaril.Calculi.ForspMetaTree.Examples
meta import Silmaril.Calculi.Forsp.Examples
meta import Silmaril.Calculi.ForspLisp.Demo

/-! # The only fuel here is the host transition count -/

namespace Silmaril.Calculi.ForspMetaTree.Checks
open Forsp

-- Resume the actual host one transition before factorial returns.
#guard
  let c := Reference.start (Examples.factorial 5)
  match runHost Reference.rules Reference.handler 54969 c with
  | .more d =>
    let last := run ForspMeta.rules (ForspMeta.handler Reference.rules Reference.handler) 1 d
    ForspMeta.decode last == some (run Reference.rules Reference.handler 607 c)
  | _ => false

#guard match Demo.reference 30000 ForspMeta.Demo.factorial with
  | .ok (some (.done s)) => s.stack.isEmpty && s.world.output == [.data 120]
  | _ => false

#guard match Demo.reference 2000 "(read car print) (17) (unused)" with
  | .ok (some (.done s)) => s.world.output == [.data 17] && s.world.input.length == 1
  | _ => false

-- Dynamic code, explicit force and a primitive fault with an updated store.
open ForspMeta.Demo.Requests in
#guard match ForspMeta.decode (runHost rules handler 4000 program) with
  | some (.error (.primitive "stop") st) =>
    st.world == 2 && st.stack == [.data 1, .data 2] && lookup "x" st.env == some (.data 1)
  | _ => false

-- An unanswered request differs from an unfinished host and a returned fault.
#guard Demo.choices 0 false == [none]
#guard Demo.choices 400 false == []
#guard Demo.choices 400 true ==
  [some (ForspMeta.Choice.success 1), some ForspMeta.Choice.refused]

-- No guest counter ever stops this recursive guest.
#guard match runHost Reference.rules Reference.handler 5000 (Reference.start Examples.omega) with
  | .more _ => true
  | _ => false

-- Two layers of the same unbounded program. Only the outer host receives fuel.
#guard
  let c := Reference.start (Obj.list [.data 42])
  let out := runHost ForspMeta.rules (ForspMeta.handler Reference.rules Reference.handler)
    30000 (start c)
  (ForspMeta.decode out).bind ForspMeta.decode == some (run Reference.rules Reference.handler 2 c)

-- The Lisp interpreter itself is the quoted Forsp guest. Only Lisp has
-- a counter (11); the intermediate Forsp machine receives no limit.
open ForspLisp in
#guard
  let e := Datum.list [.sym "+", .num 19, .num 23]
  let out := runHost Host.rules (Host.handler Profiles.extended) 200000 (Host.start 11 e)
  (ForspMeta.decode out).bind Host.observe == some (.done (.datum (.num 42)))

end Silmaril.Calculi.ForspMetaTree.Checks
