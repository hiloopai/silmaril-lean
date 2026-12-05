module

import Silmaril.Cerberus.Bmc.ScalarParamInit.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.ScalarParamInit.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcScalarParamInit

open Silmaril.Cerberus
open Bmc.ScalarParamInit Bmc.Preexec Bmc.PreexecCat Bmc.Cat Bmc.ConcreteRC11

private abbrev E := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def pointer : Sym := ⟨⟨[]⟩, 6, .id "arg"⟩
private def intType : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def param : Parameter := ⟨pointer, .object .pointer, intType⟩
private def input (p : Parameter) : ScalarInputs p := ⟨17, ⟨48⟩, 4, 4, -3, by decide, by decide⟩
private def load : E := .mk [] (.action (.mk .pos (.mk .unknown () (.load
  (.mk [] .ctype (.val (.ctype intType))) (.mk [] (.object .pointer) (.sym pointer)) .na))))
private def fence : E := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def body : E := .mk [] (.sseq (.mk [] (.base (none, .loaded .integer))) load fence)
private def gen := generate (σ := Unit) param (input param) (fun _ => none) body ⟨[], [], []⟩

#guard match gen with
  | none => false
  | some g => ids g.preexec == [0, 2, 3] && g.preexec.initialActions.map (·.id) == [0] &&
    g.preexec.actions.map (·.id) == [2, 3] && g.preexec.po == [(2, 3)] && g.preexec.asw.isEmpty &&
    g.entries.map (·.form) == [.store .na, .load .na, .fence .seqCst] &&
    g.row.span.max.index == 51 && activeB g.preexec () 0

private def badParam : Parameter := { param with type := .loaded .pointer }
private def badType : Parameter := { param with objectType := .mk [] (.basic (.integer (.signed .long))) }
#guard (project badParam (input badParam)).isNone
#guard (project badType (input badType)).isNone

-- The test supplies a read evaluation agreeing with the explicit initializer
-- value and span, and chooses the generated init vertex as the RF source.
#guard match gen with
  | none => false
  | some g =>
    if h : (ids g.preexec).length = 3 then
      let init : Vertex g.preexec := ⟨0, by rw [h]; decide⟩
      let read : Vertex g.preexec := ⟨1, by rw [h]; decide⟩
      let kind := fun v => (g.event (fun _ => 0) v).form.kind
      match Bmc.SameLoc.build kind (fun _ => g.row.span) with
      | none => false
      | some loc =>
        let f : Bmc.BaseWitness.ValueFacts (ids g.preexec).length :=
          ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => some true,
            fun r s => r == read && s == init && g.row.input.specifiedInteger == -3⟩
        let c := g.candidate (fun _ => 0) loc (fun _ => init) (fun v => if v == init then 0 else 1) f
        let η := c.envForRC11 g.preexec () false
        c.checkPartition g.preexec && Bmc.BaseWitness.checkPreexec g.preexec () c.witness &&
          η.baseSet .i init && η.active init && !η.visible init && η.baseRel .rf init read && η.baseRel .rfe init read &&
          !(Bmc.BaseWitness.checkPreexec g.preexec () { c.witness with rfInv := fun _ => read })
    else false

end Silmaril.Tests.Cerberus.BmcScalarParamInit
