module

import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcInitializedCandidate

open Silmaril.Cerberus Core Silmaril.Logic.Smt
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedCandidate

private abbrev EE := E Codec.wireModel Unit
private abbrev PE := Pexpr Codec.wireModel BaseType Sym
private def arg : Sym := ⟨⟨[]⟩, 1, .id "arg"⟩
private def dst : Sym := ⟨⟨[]⟩, 2, .id "destination"⟩
private def binder : Sym := ⟨⟨[]⟩, 3, .id "read"⟩
private def ty : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def param : ScalarParamInit.Parameter := ⟨arg, .object .pointer, ty⟩
private def input : ScalarParamInit.ScalarInputs param := ⟨17, ⟨100⟩, 4, 4, -7, by decide, by decide⟩
private def tyExpr : PE := .mk [] .ctype (.val (.ctype ty))
private def ptr (s : Sym) : PE := .mk [] (.object .pointer) (.sym s)
private def tree : EE :=
  let load : EE := .mk [] (.action (.mk .neg (.mk .unknown () (.load tyExpr (ptr arg) .relaxed))))
  let store : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.store false tyExpr (ptr dst)
    (.mk [] (.loaded .integer) (.sym binder)) .relaxed))))
  .mk [] (.wseq (.mk [] (.base (some binder, .loaded .integer))) load store)

private def keys : CoreDirectData.InputKeys := fun k => k == arg.key || k == dst.key
private abbrev P := Profile Unit param input keys tree

-- Evaluate the base witness and the small RF/copy/initializer blocks. The
-- library's per-model theorem retains the ordinary CAT assertions as well.
private def check (p : P) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    Bool × Bool × Bool × Bool :=
  let x := p.fixed () obs loc
  let sites := p.sites obs
  let terms := ScalarRfScript.inputs x.active
  let ρ := ScalarRfScript.encode w values
  let eval := fun t : Term =>
    t.eval (ScalarRfScript.declarations (ids p.metadata.preexec).length) ρ == some (.bool true)
  (((ScalarRfSmt.gateFixed sites x).witness w).check x.active x.initial,
    (ScalarRfSmt.rfAssertions sites x terms).all eval,
    (CoreCopySmt.assertions p.table terms).all eval,
    eval p.initPayloadTerm)

-- Explicit observations, not ABI/address evaluation. The destination's span
-- is disjoint, so it cannot supply the load. The load chooses the init write.
private def regression : Bool := Id.run do
  let some p := compile Unit param input keys tree | return false
  let [(r, s)] := p.body.table.pairs | return false
  let read := p.lift r
  let store := p.lift s
  let span : Vertex p.body.metadata.preexec → SameLoc.Span := fun i =>
    if i == r then ⟨⟨100⟩, ⟨103⟩⟩ else ⟨⟨108⟩, ⟨111⟩⟩
  let obs : Inputs p := ⟨span, fun i => some ⟨.int, (span i).base.index, -128, 127⟩,
    -128, 127, fun _ => 1, fun _ => false, fun _ _ => false⟩
  let some loc := p.location obs | return false
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨fun _ => p.init, fun i => i.val⟩
  let values := fun (init r s : Int) =>
    (⟨fun i => if i == read then some r else none,
      fun i => if i == p.init then some init else if i == store then some s else none⟩ :
        ScalarValues (ids p.metadata.preexec).length)
  let fixed := p.fixed () obs loc
  return ids p.metadata.preexec == [0, 2, 5] && p.metadata.preexec.data.isEmpty &&
    fixed.initial p.init && fixed.active p.init && loc read p.init && !loc read store &&
    check p obs loc w (values (-7) (-7) (-7)) == (true, true, true, true) &&
    check p obs loc w (values (-8) (-8) (-8)) == (true, true, true, false) && -- initializer mismatch
    check p obs loc w (values (-7) (-7) (-8)) == (true, true, false, true) && -- copy mismatch
    check p obs loc { w with rf := fun _ => store } (values (-7) (-7) (-7)) == (false, false, true, true)

#guard regression

end Silmaril.Tests.Cerberus.BmcInitializedCandidate
