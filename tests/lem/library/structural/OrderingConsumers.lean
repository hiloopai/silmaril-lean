module

public import OrderingModel

/-! # The client terms in the same table as the constructor equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open Core
open scoped Core
def call (o : Op) : Closed F (ref o).type := .global (ref o)

def consumers (bad : Bool) : List (Closed F .bool) :=
  let test := fun o => Term.app (call (.test o))
  let yes := call .yes
  let no := call .no
  let id := call .identity
  let n := call .absent
  let j := Term.app (call .just)
  let m := Term.app (call .maybe) (call .ff)
  let s := lem_app% (call .ordinary) [call .ff, call .bb]
  let l := Term.app (call .l)
  let r := Term.app (call .r)
  let h := lem_app% (call .mixed) [call .fb, call .bf]
  [test .eq (lem_app% m [n, n]), test .lt (lem_app% m [n, j no]),
   test .gt (lem_app% m [j yes, n]), test .lt (lem_app% m [j no, j yes]),
   test .eq (lem_app% m [j id, j no]),
   .app (call .neg) (lem_app% (call .equiv) [.app id (.bool true), .app no (.bool true)]),
   test .gt (lem_app% s [l yes, l no]), test .lt (lem_app% s [r (.bool false), r (.bool true)]),
   test (if bad then .gt else .lt) (lem_app% s [l yes, r (.bool false)]),
   test .gt (lem_app% s [r (.bool false), l yes]),
   test .lt (lem_app% (call .nested) [m, call .bb, .app (call .ln) n, .app (call .ln) (j id)]),
   test .lt (lem_app% (call .cross) [call .fb, j no, .app (call .bit) (.bool true)]),
   test .gt (lem_app% h [l yes, .app (call .lb) (.bool false)]),
   test .lt (lem_app% h [r (.bool false), .app (call .rb) id])]

set_option maxHeartbeats 2000000 in
theorem consumer_values {w root} (C : Client w root) (bad : Bool) :
    (consumers bad).map (fun v => @Term.value _ w.types _ _ (model C) v Fin.elim0) = values C bad := by
  let _ := w.types
  dsimp only [consumers, List.map, call, Term.value, Term.eval]
  simp only [at_ref]
  rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
