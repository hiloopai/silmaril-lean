module

import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
meta import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Standard.Cmm.Parameters.Tests
open Elaboration

-- The same position and literal as det_read. The Boolean body
-- distinguishes a real hit from the designated miss result.
private def rows := "type box = <| enabled : bool |>
  let pick (Xo,Xw,_::(\"vse\",vse)::_) = if Xo.enabled then vse else Xw"

private def client := "open import Rows
  let x = <| enabled = true |>
  assert hit : pick (x,false,[(\"any\",false);(\"vse\",true)])
  assert extra : pick (x,false,[(\"first\",false);(\"vse\",true);(\"last\",false)])
  assert empty : pick (x,true,[])
  assert short : pick (x,true,[(\"vse\",true)])
  assert wrong : pick (x,true,[(\"vse\",true);(\"hb\",true)])"

private def observe {D r} (a : Adapter r D) (fs : List Surface.File) : Check (List Bool) :=
  (linkFilesWith _ _ a.hooks fs).bind fun base =>
    (parseSources [("use.lem",client)]).bind fun use =>
      (Elaboration.linkAfter a.hooks base use).map fun dev =>
        if (formal? dev ["Rows","pick"]).isSome then dev.claims.map Claim.run else []

private def test (isa : Bool) (src : String) : Check (List Bool) :=
  (parseSources [("rows.lem",src)]).bind fun fs =>
    if isa then (prepare .isabelle fs).bind fun p => observe (isabelle p) fs
    else (prepare .hol fs).bind fun p => observe (hol p) fs

#guard [true, false].all fun isa =>
  (test isa rows).toOption == some [true,true,false,false,false] &&
    !(Standard.linkSources (if isa then .isabelle else .hol) [("rows.lem",rows)]).isOk &&
    !(test isa (rows.replace "then vse" "then absent")).isOk &&
    !(test isa (rows ++ "\nlet bad = match true with true -> false end")).isOk

run_elab do
  for decl in [``verify?, ``hol_denotes, ``isabelle_denotes] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end Silmaril.Logic.Lem.Standard.Cmm.Parameters.Tests
