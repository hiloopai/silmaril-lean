module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import tests.cerberus.BmcCachedCatChecks
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import tests.cerberus.BmcCachedCatChecks
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

namespace Silmaril.Tests.Cerberus.BmcGlobalScalarInit

open Silmaril.Cerberus Core Bmc Bmc.GlobalScalarInit Bmc.Preexec Bmc.PreexecCat
open Bmc.CoreVariadic (ScalarValues)

private def sym (n : Nat) (display : String) : Sym := ⟨⟨[]⟩, n, .id display⟩
private def global : Sym := sym 1 "g"
private def pointer : Sym := sym 2 "pointer binder"
private def value : Sym := sym 3 "literal binder"
private def converter : Sym := sym 4 "conv_loaded_int"
private def location : Loc := .point "global.c" 1 1
private abbrev PE := Pexpr Codec.wireModel BaseType Sym
private abbrev Act := ActionNode Codec.wireModel BaseType Sym

private def ty : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def ctype : PE := .mk [] .ctype (.val (.ctype ty))
private def sizeAlign : PE := .mk [] (.object .integer) (.ctor .ivAlignof [ctype])
private def pexpr (s : Sym) : PE := .mk [] (.object .pointer) (.sym s)
private def rexpr (s : Sym) : PE := .mk [] (.loaded .integer) (.sym s)
private def lit : PE := .mk [.value (.integer (.signed .int))] (.loaded .integer)
  (.val (.loaded (.specified (.integer 17))))
private def rhs : PE := .mk [] (.loaded .integer)
  (.call (.sym (sym 4 "call-site alias")) [ctype, rexpr (sym 3 "value alias")])
private def create (owner : Sym := global) : Act := .create sizeAlign ctype (.source location [owner])
private def action (node : Act) (ann : List Annot := []) : Body := .mk ann (.action (.mk .pos (.mk location () node)))
private def store (lock : Bool := false) (op : PE := rhs) : Body :=
  action (.store lock ctype (pexpr (sym 2 "address alias")) op .na)
private def body (created : Body := action (create global)) (stored : Body := store false rhs)
    (ret : Sym := pointer) (input : PE := lit) : Body :=
  .mk [.loc location] (.sseq (.mk [] (.base (some pointer, .object .pointer))) created
    (.mk [] (.sseq (.mk [] (.base (some value, .loaded .integer)))
      (.mk [.std "§6.5#2"] (.bound (.mk [.expr] (.pure input))))
      (.mk [] (.sseq (.mk [] (.base (none, .unit))) stored (.mk [] (.pure (pexpr ret))))))))

-- Typed Core data, independently assembled from the pinned translation
-- spine. The runtime declaration tests the signature lookup, not evaluation.
private def fixture (b : Body := body) (t : Ctype := ty) : TypedFile :=
  ⟨none, .normal, ∅, Map.ofList [(converter, .function (.loaded .integer)
    [(sym 5 "destination type", .ctype), (sym 6 "incoming integer", .loaded .integer)] (rexpr (sym 6 "argument")))],
    ∅, [(global, .definition (.object .pointer, t) b)], ∅, ∅, ∅, ∅, ∅⟩

private def observed : Observations := ⟨20, 21, 9, ⟨240⟩, 4, 4, -128, 127, some 17⟩
private def file : TypedFile := fixture body ty

-- File lookup, exact paths, mode and layout, without treating the conversion
-- call as the identity: its evaluated value is a checked supplied observation.
#guard Id.run do
  let some p := project file converter observed | return false
  let [created, stored] := CoreVariadic.occurrences [] p.sourceDecl.shape.body | return false
  return p.sourceDecl.name.key == global.key && p.sourceDecl.shape.literal == 17 &&
    created.1 == [0] && stored.1 == [1, 1, 0] &&
    p.pointer == (9, ⟨240⟩) && p.span.base.index == 240 && p.span.max.index == 243 &&
    (p.payload .create).isNone && p.payload .store == some 17 &&
    (p.event 4 .create).thread == .initial && (p.event 4 .store).thread == .ordinary 4

#guard
  let reject := fun f : TypedFile => (select f converter).isNone
  reject {file with globs := []} &&
  reject {file with globs := [(global, .declaration (.object .pointer, ty))]} &&
  reject {file with globs := file.globs ++ file.globs} &&
  reject {file with stdlib := ∅} &&
  reject (fixture body (.mk [] (.basic (.integer (.unsigned .int))))) &&
  reject (fixture (body (action (create pointer))) ty) &&
  reject (fixture (body (action (create global) [.cerb (.withAddress 240)])) ty) &&
  reject (fixture (body (action (.create (.mk [] (.object .integer) (.val (.object (.integer 4))))
    ctype (.source location [global])))) ty) &&
  reject (fixture (body (action (.createReadOnly sizeAlign ctype lit (.source location [global])))) ty) &&
  reject (fixture (body (action (create global)) (store true rhs)) ty) &&
  reject (fixture (body (action (create global)) (store false (rexpr value))) ty) &&
  reject (fixture (body (action (create global)) (store false rhs) global) ty) &&
  reject (fixture (body (action (create global)) (store false rhs) pointer
    (.mk [] (.loaded .integer) (.val (.loaded (.unspecified ty))))) ty)

#guard
  let reject := fun o => (project file converter o).isNone
  reject {observed with createId := 21} && reject {observed with bytes := 0} &&
    reject {observed with alignment := 0} && reject {observed with hi := 16} &&
    reject {observed with converted := none} && reject {observed with converted := some 18}

private def tail : SourceInput Unit :=
  ⟨[⟨30, .neg, fun _ => true, "tail-root"⟩, ⟨31, .pos, fun _ => true, "tail-child"⟩], 0,
    fun id => if id = 30 then 4 else 5, fun t => if t = 5 then some 4 else none,
    [(30, 31)], ⟨[], [], []⟩⟩

#guard Id.run do
  let some g := project file converter observed | return false
  let s := g.source 4 tail
  return s.actions.map Preexec.Action.id == [20, 21, 30, 31] &&
    s.order == [(21, 31), (21, 30), (20, 31), (20, 30), (20, 21), (30, 31)] &&
    s.build.initialActions.map Preexec.Action.id == [20] && s.build.actions.map Preexec.Action.id == [21, 30, 31] &&
    s.build.po == [(21, 30)] && s.build.asw == [(21, 31), (30, 31)]

-- Report and blocker masks on the two prefix rows alone; not a CAT verdict
-- or an RF/solver example. Tagging the explicit store as initial would hide it.
#guard Id.run do
  let some g := project file converter observed | return false
  let empty : SourceInput Unit := ⟨[], 0, fun _ => 4, fun _ => none, [], ⟨[], [], []⟩⟩
  let p := (g.source 4 empty).build
  let c : ConcreteRC11.Candidate (ids p).length :=
    ⟨fun i => g.event 4 (if i.val = 0 then .create else .store), fun _ _ => true, id, fun i => i.val,
      ⟨fun i => i.val == 0, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩
  return c.checkPartition p && (GenericExtraction.projectedActions p () c false).map (fun a => a.id) == [21] &&
    (GenericExtraction.footprint p () c false).guardTrue == [20, 21]

private def reader : Sym := sym 10 "read_g"
private def loadBinder : Sym := sym 11 "rvalue binder"
private def loadRef : Sym := sym 11 "rvalue alias"
private def loadBody (address : Sym) (operand : Sym := loadRef) : Body :=
  .mk [] (.wseq (.mk [] (.base (some loadBinder, .object .pointer)))
    (.mk [] (.pure (pexpr address)))
    (action (.load ctype (.mk [.loc location] (.object .pointer) (.sym operand)) .na)))

private def readFile (address : Sym) (operand : Sym := loadRef) : TypedFile :=
  { file with
    funs := Map.ofList [(reader, .procedure location none (.loaded .integer) [] (loadBody address operand))]
    funInfo := Map.ofList [(sym 10 "funinfo alias", (location, ⟨[]⟩, ty, [], false, true))] }

private def readName : Sym := sym 10 "query alias"
private def readGlobal : Sym := sym 1 "global load alias"
private def erasedProgram : Core.Dynamics.Program := ⟨none, .normal, ∅, ∅, ∅, [], ∅, ∅, ∅, ∅, ∅⟩
private def wrong : Core.Dynamics.Val := .object (.pointer (.allocated 99 240))
private def ambient : Core.Dynamics.Env := Map.ofList [(readGlobal, wrong), (pointer, .false), (loadRef, wrong)]

#guard Id.run do
  let f := readFile readGlobal
  let some p := BodyRead.prepare f converter readName observed 22 ambient | return false
  let env := BodyRead.entryEnv p.global ambient
  let e := p.load
  let .ok v := Core.Dynamics.evalUpdate ∅ 1 erasedProgram (.mk e.globalAnn () (.sym e.globalRef)) env | return false
  let some binds := Core.Dynamics.matchPattern e.pattern v | return false
  let hasValue := match Core.Dynamics.evalUpdate ∅ 1 erasedProgram
      (.mk e.pointerAnn () (.sym e.pointer)) (Core.Dynamics.extendEnv binds env), env.lookup pointer with
    | .ok (.object (.pointer (.allocated prov base))), some .false => prov == 9 && base == 240
    | _, _ => false
  return hasValue && e.globalRef.key == global.key && e.pointer.key == loadBinder.key &&
    (CoreVariadic.occurrences [] e.body).map Prod.fst == [[1]] && e.pointerAnn == [.loc location] &&
    CoreActionMetadata.classify p.id e.action == some ⟨22, .pos, .load .na⟩ &&
    p.span.base.index == 240 && p.span.max.index == 243 && p.site == some ⟨.int, 240, -128, 127⟩ &&
    (BodyRead.readPointer p.global p.load ambient).isNone && -- same address, wrong provenance
    (BodyRead.readPointer p.global p.load ∅).isNone

#guard
  let f := readFile readGlobal
  let reject := fun f => (BodyRead.prepare f converter readName observed 22 ambient).isNone
  reject (readFile pointer) && -- private create binder, not the global key
  reject (readFile readGlobal readGlobal) && -- bypasses the weak-sequence binder
  reject {f with funInfo := ∅} &&
  reject {f with funInfo := Map.ofList [(reader, (location, ⟨[]⟩, ty, [], true, true))]} &&
  reject {f with funs := Map.ofList [(reader, .procedure location none (.loaded .integer)
    [(value, .loaded .integer)] (loadBody readGlobal))]} &&
  (BodyRead.prepare f converter readName observed 21 ambient).isNone

private theorem encodedRange {n : Nat} (w : WitnessSmt.Choices n) (vs : ScalarValues n) :
    @WitnessSmt.InRange n (ScalarRfScript.encode w vs) := by
  intro i
  have he := (ScalarRfScript.encode_represents w vs).rf i
  simp [WitnessSmt.readInt, he, (w.rf i).isLt]

-- Bounded RC11 checks and the unchanged generic projection on one decoded
-- model. No expanded-script or external-solver evaluation is used here.
#guard Id.run do
  let some g := BodyRead.prepare (readFile readGlobal) converter readName observed 22 ambient | return false
  let source := g.global.source 5 (g.tail 4)
  let p := g.preexec 4
  let [init, store, read] := Cat.vertices (ids p).length | return false
  let event := fun i => if i == init then g.global.event 4 .create else
    if i == store then g.global.event 4 .store else g.load.event 4
  let span := fun i => if i == read then g.span else g.global.span
  let some loc := SameLoc.build (fun i => (event i).form.kind) span | return false
  let metadata : PreexecSmt.Metadata p := ⟨event, loc,
    ⟨fun i => i == init, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩
  let fixed := metadata.fixed ()
  let sites : ScalarRfSmt.Sites (ids p).length := fun i =>
    if i == read then g.site else if i == store then
      some ⟨.int, g.global.pointer.2.index, g.global.observed.lo, g.global.observed.hi⟩
    else none
  let bounded := fun (w : WitnessSmt.Choices (ids p).length) (vs : ScalarValues (ids p).length) =>
    let x := ScalarRfSmt.decodedFixed sites fixed vs
    metadata.checkPartition && (vs.storePayload init).isNone && vs.storePayload store == g.global.payload .store &&
      (x.witness w).check x.active x.initial &&
      (match CachedCatChecks.evalChecks (x.env w) Cat.RC11.program with
      | .ok checks => checks.length == 5 && checks.all id
      | .error _ => false)
  let choices : WitnessSmt.Choices (ids p).length := ⟨fun i => if i == read then store else i, fun i => i.val⟩
  let values : ScalarValues (ids p).length :=
    ⟨fun i => if i == read then some 17 else none, fun i => if i == store then g.global.payload .store else none⟩
  let model := ScalarRfScript.encode choices values
  let w := WitnessSmt.decode model (encodedRange choices values)
  let decoded := ScalarRfScript.decodeValues _ model
  let c := metadata.candidate w
  let blocked := GenericExtraction.footprint p () c false
  return source.order == [(21, 22), (20, 22), (20, 21)] &&
    ids p == [20, 21, 22] && p.po == [(21, 22)] && p.asw.isEmpty && p.data.isEmpty && bounded w decoded &&
    w.rf read == store && decoded.readResult read == some 17 && decoded.storePayload store == some 17 &&
    !(bounded { w with rf := fun i => if i == read then init else w.rf i } decoded) &&
    !(bounded w { decoded with readResult := fun _ => some 18 }) &&
    !(bounded w { readResult := fun _ => some 18, storePayload := fun i => if i == store then some 18 else none }) &&
    (GenericExtraction.projectedActions p () c false).map (·.id) == [21, 22] &&
    GenericExtraction.reportRelation p () c false .rf == [(21, 22)] &&
    GenericExtraction.reportRelation p () c false .co == [] &&
    blocked.guardTrue == [20, 21, 22] && blocked.rfTrue == [(21, 22)] && blocked.coTrue == [(20, 21)]

end Silmaril.Tests.Cerberus.BmcGlobalScalarInit
