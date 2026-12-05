module

import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import tests.cerberus.BmcCachedCatChecks
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
meta import tests.cerberus.BmcCachedCatChecks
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

-- Evaluate the small SMT blocks independently, including mismatch cases.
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

private def semanticCheck (p : P) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) : Bool :=
  let x := ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values
  (x.witness w).check x.active x.initial && values.checkCopies x.active p.table.pairs &&
    values.storePayload p.init == some input.specifiedInteger &&
    (match CachedCatChecks.evalChecks (x.env w) Cat.RC11.program with
     | .ok checks => checks.all id
     | .error _ => false)

private theorem semanticCheck_iff (p : P) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    semanticCheck p obs loc w values = true ↔ p.Bounded () obs loc w values := by
  let x := ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values
  unfold semanticCheck Profile.Bounded WitnessSmt.Passes
  simp only [CachedCatChecks.evalChecks_eq, Bool.and_eq_true, ScalarValues.checkCopies_iff, beq_iff_eq]
  have ha : (ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values).active = (p.fixed () obs loc).active := rfl
  simp only [ha]
  cases Cat.RC11.program.evalChecks (x.env w) <;> simp [and_assoc, and_left_comm, and_comm]

private def checkBounded (p : P) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) : Bool :=
  @decide (p.Bounded () obs loc w values) (decidable_of_iff _ (semanticCheck_iff p obs loc w values))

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
  let good := values (-7) (-7) (-7)
  let ρ := ScalarRfScript.encode w good
  have hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ := by
    intro i
    have he := (ScalarRfScript.encode_represents w good).rf i
    simp [WitnessSmt.readInt, show ρ (WitnessSmt.name i.val) = _ from he, (w.rf i).isLt]
  let decoded := ScalarRfScript.decodeValues _ ρ
  let recovered := WitnessSmt.decode ρ hr
  let c := (p.decodedMetadata () obs loc decoded).candidate recovered
  let pre := p.metadata.preexec
  let footprint := GenericExtraction.footprint pre () c false
  let reported := GenericExtraction.projectedActions pre () c false
  return ids p.metadata.preexec == [0, 2, 5] && p.metadata.preexec.data.isEmpty &&
    fixed.initial p.init && fixed.active p.init && loc read p.init && !loc read store &&
    recovered.rf read == p.init && checkBounded p obs loc recovered decoded &&
    footprint.guardTrue == [0, 2, 5] && footprint.rfTrue == [(0, 2)] &&
    reported.map GenericExtraction.ActionView.id == [2, 5] &&
    (GenericExtraction.reportRelation pre () c false .rf).isEmpty &&
    check p obs loc w (values (-7) (-7) (-7)) == (true, true, true, true) &&
    check p obs loc w (values (-8) (-8) (-8)) == (true, true, true, false) && -- initializer mismatch
    check p obs loc w (values (-7) (-7) (-8)) == (true, true, false, true) && -- copy mismatch
    check p obs loc { w with rf := fun _ => store } (values (-7) (-7) (-7)) == (false, false, true, true)

#guard regression

end Silmaril.Tests.Cerberus.BmcInitializedCandidate
