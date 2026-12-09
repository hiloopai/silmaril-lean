module

public import Silmaril.Logic.Smt.Defs

import Silmaril.Logic.Smt.Exchange.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill.Thms
meta import Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill.Defs
meta import Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier.Defs
meta import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Thms
meta import Silmaril.Logic.Smt.Exchange.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs

namespace Silmaril.Tests.Cerberus.BmcGlobalScalarInit

open Silmaril.Cerberus Core Bmc Bmc.GlobalScalarInit Bmc.Preexec Bmc.PreexecCat
open BodyRead.Smt
open Silmaril.Logic.Smt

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

-- An allocated Kill operand at a different address can violate the clause;
-- an equal numeric address with different provenance does not. No Kill is run.
#guard Id.run do
  let some p := BodyRead.prepare (readFile readGlobal) converter readName observed 22 ambient
    | return false
  let k := sym 12 "kill symbol"
  let killEnv (prov addr : Int) : Core.Dynamics.Env :=
    Map.ofList [(k, .object (.pointer (.allocated prov addr)))]
  let obs : InitializedLifetime.PairFacts := ⟨23, true, true, false⟩
  let check := InitializedLifetime.checkPair p
  return check obs (killEnv 9 244) k == some false &&
    check obs (killEnv 99 240) k == some true &&
    check {obs with beforeKill := true} (killEnv 9 244) k == some true &&
    check {obs with killGuard := false} (killEnv 9 244) k == some true &&
    check {obs with loadGuard := false} (killEnv 9 244) k == some true &&
    check {obs with id := p.id} (killEnv 9 244) k == some true &&
    (check obs ∅ k).isNone &&
    (check obs (Map.ofList [(k, .object (.pointer (.unprovenanced 240)))]) k).isNone

-- The wildcard sequence and IDs are supported. Replacing only the fence
-- with a symbol Kill tests strict action admission independently of the bind.
#guard Id.run do
  let wrap (first : Act) : Body := .mk [] (.sseq (.mk [] (.base (none, .unit)))
    (action first) (action (.load ctype (pexpr loadRef) .na)))
  let good := wrap (.fence .seqCst)
  let bad := wrap (.kill (.static ty) (pexpr loadRef))
  let idsOf := fun path => if path == [0] then some 23 else if path == [1] then some 22 else none
  let deps : DependencyCandidates := ⟨[], [], []⟩
  let facts : CoreAdapter.Facts Codec.wireModel Unit BaseType Sym Unit :=
    ⟨fun path _ => (idsOf path).map fun id => ⟨id, "supplied leaf"⟩, fun _ _ => none⟩
  let strictRejected := match CoreAdapter.lower facts [] bad with
    | .error (.unsupportedAction [0]) => true
    | _ => false
  let metadata := CoreActionMetadata.generate (σ := Unit) (fun _ => none) idsOf
  let variadic := CoreVariadic.generate (σ := Unit) (fun _ => none)
  return (CoreAdapter.lowerPreexec facts good deps).toOption.isSome && strictRejected &&
    (metadata good deps).isSome && (metadata bad deps).isNone &&
    (variadic good).isSome && (variadic bad).isNone

-- Here the Kill row and symbol both come from the scoped Core producer.
#guard Id.run do
  let f := readFile readGlobal
  let some p := BodyRead.prepare f converter readName observed 22 ambient | return false
  let k := sym 12 "kill operand"
  let kill := action (.kill (.static ty) (pexpr k))
  let combine (readerBody : Body) := (.mk [] (.sseq (.mk [] (.base (none, .unit))) kill readerBody) : Body)
  let b := combine p.load.body
  let on := fun (g : CoreActionMetadata.Generated Unit) => do
    let [killVertex, loadVertex] := Cat.vertices (ids g.preexec).length | none
    if (ids g.preexec) != [23, 22] || (g.row loadVertex).1 != [1, 1] then none else
      let env : Core.Dynamics.Env := Map.ofList [(k, .object (.pointer (.allocated 9 244)))]
      some ((fun _ _ => false), loadVertex, killVertex, env)
  let idsOf := fun path => if path == [0] then some 23 else if path == [1, 1] then some 22 else none
  let deps : DependencyCandidates := ⟨[], [], []⟩
  let fKill := { f with funs := Map.ofList [(reader, .procedure location none (.loaded .integer) []
    (.mk [] (.wseq (.mk [] (.base (some loadBinder, .object .pointer)))
      (.mk [] (.pure (pexpr readGlobal))) kill)))] }
  let live : CoreGuard.Bindings Sym Unit := fun s =>
    if s.key == p.load.globalRef.key then some (fun _ => true) else none
  let generate := InitializedLifetime.GeneratedKill.generate (σ := Unit) p
  return (BodyRead.prepare fKill converter readName observed 22 ambient).isNone &&
    (generate (fun _ => none) idsOf b deps).isSome &&
    (generate live idsOf b deps).isNone &&
    (InitializedLifetime.GeneratedKill.generate (σ := Unit) p (fun _ => none) idsOf
      (combine (loadBody pointer)) deps).isNone &&
    (ScopedBody.certify (σ := Unit) (fun _ => none) [] p.load.body).toOption.isNone &&
    InitializedLifetime.GeneratedKill.check b (fun _ => none) idsOf deps 4 () on p == some false

-- The admitted body itself has no Kill. Extend its carrier explicitly to
-- test source pair selection (without claiming lowering of the new rows).
#guard Id.run do
  let some p := BodyRead.prepare (readFile readGlobal) converter readName observed 22 ambient
    | return false
  let base := p.preexec 4
  let row (id : Nat) (active : Bool) : Preexec.Action Unit := ⟨id, .pos, fun _ => active, "ignored"⟩
  let pre := { base with
    initialActions := base.initialActions ++ [row 23 true]
    actions := base.actions ++ [row 24 false, row 25 true, row 26 true, row 27 true] }
  if hu : (ids pre).Nodup then
    let src : InitializedLifetime.Carrier.Source pre := ⟨hu, fun i =>
      let form := match i.val with
        | 1 | 4 => ConcreteRC11.Form.kill
        | 3 => .load .na
        | 5 | 6 | 7 => .memop
        | _ => .store .na
      ⟨if i.val < 2 then .initial else .ordinary 4, form⟩,
      fun i => if i.val == 5 then .ptrValidForDeref else if i.val == 6 then .ptrDiff else .ptrArrayShift⟩
    let [_, initialKill, _, load, ordinaryKill, _, _, _] := Cat.vertices (ids pre).length
      | return false
    let k := sym 12 "kill operand"
    let env : Core.Dynamics.Env := Map.ofList [(k, .object (.pointer (.allocated 9 244)))]
    let check := InitializedLifetime.Carrier.checkLoadPair src ()
    return ((InitializedLifetime.Carrier.candidates src).map fun (a, b) =>
      (actionId pre a, actionId pre b)) ==
        [(27, 24), (27, 23), (26, 24), (26, 23), (24, 24), (24, 23),
         (22, 24), (22, 23), (21, 24), (21, 23)] &&
      check (fun _ _ => false) p load initialKill env k == some false &&
      check (fun a b => a == initialKill && b == load) p load initialKill env k == some false &&
      check (fun a b => a == load && b == initialKill) p load initialKill env k == some true &&
      check (fun _ _ => false) p load ordinaryKill env k == some true &&
      (check (fun _ _ => false) p load load env k).isNone
  else return false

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

-- Evaluate the emitted non-CAT terms with the actual SMT interpreter,
-- and run the bounded CAT checks on the choices decoded from that model.
-- `holds_encode_iff` covers the full expanded CAT block semantically.
#guard Id.run do
  let some g := BodyRead.prepare (readFile readGlobal) converter readName observed 22 ambient | return false
  let source := g.global.source 5 (g.tail 4)
  let p := g.preexec 4
  let [init, store, read] := Cat.vertices (ids p).length | return false
  let some q := profile g 4 | return false
  let x := q.fixed
  let ss := sites g 4
  let Γ := declarations (ids p).length
  let localTerms := WitnessSmt.ranges (ids p).length ++ WitnessSmt.baseTerms (ScalarRfSmt.gateFixed ss x) ++
    ScalarRfSmt.rfAssertions ss x (inputs g 4 x.active)
  let evalTerms := fun (ρ : Model) => localTerms.all fun t => t.eval Γ ρ == some (.bool true)
  let choices : WitnessSmt.Choices (ids p).length := ⟨fun i => if i == read then store else i, fun i => i.val⟩
  let model := encode choices 17
  let w := WitnessSmt.decode model (encode_inRange choices 17)
  let z := WitnessSmt.readInt model BodyRead.Smt.readName
  let decoded := values g 4 z
  let d := ScalarRfSmt.decodedFixed ss x decoded
  let catOK := match Cat.Cached.evalChecks (d.env w) Cat.RC11.program with
    | .ok checks => checks == List.replicate 5 true
    | .error _ => false
  let c := q.candidate w z
  let blocked := GenericExtraction.footprint p () c false
  return source.order == [(21, 22), (20, 22), (20, 21)] &&
    ids p == [20, 21, 22] && p.po == [(21, 22)] && p.asw.isEmpty && p.data.isEmpty &&
    q.metadata.checkPartition && evalTerms model && (d.witness w).check d.active d.initial && catOK &&
    w.rf read == store && decoded.readResult read == some 17 && decoded.storePayload store == some 17 &&
    (decoded.storePayload init).isNone &&
    !(evalTerms (encode { w with rf := fun i => if i == read then init else w.rf i } z)) &&
    !(evalTerms (encode { w with clock := fun _ => 0 } z)) && !(evalTerms (encode w 18)) &&
    !(evalTerms (fun s => if s = WitnessSmt.name read.val then .int 3 else model s)) &&
    (GenericExtraction.projectedActions p () c false).map (·.id) == [21, 22] &&
    GenericExtraction.reportRelation p () c false .rf == [(21, 22)] &&
    GenericExtraction.reportRelation p () c false .co == [] &&
    blocked.guardTrue == [20, 21, 22] && blocked.rfTrue == [(21, 22)] && blocked.coTrue == [(20, 21)]

-- Freeze finite models between blocks rather than repeatedly calling a
-- nested chain of extension closures. Lookup is exact on every cached key.
private theorem lookupSnapshot {α : Type} (xs : List String) (f : String → α) {x : String} (hx : x ∈ xs) :
    (xs.map (fun k => (k, f k))).lookup x = some (f x) := by
  induction xs with
  | nil => contradiction
  | cons k ks ih =>
    by_cases he : x = k
    · subst k; simp
    · have hn : (x == k) = false := by simp [he]
      simpa [List.lookup, hn] using ih ((List.mem_cons.mp hx).resolve_left he)

@[noinline] private def snapshot (Γ : List (String × Ty)) (ρ : Model) : Model × Unit :=
  let cells := (Γ.map Prod.fst).map (fun k => (k, ρ k))
  (fun x => (cells.lookup x).getD (.bool false), ())

private theorem snapshot_agrees (Γ : List (String × Ty)) (ρ : Model) :
    FiniteGuarded.Staged.Agrees Γ ρ (snapshot Γ ρ).1 := by
  intro d hd
  change (((Γ.map Prod.fst).map fun k => (k, ρ k)).lookup d.1).getD (.bool false) = ρ d.1
  rw [lookupSnapshot _ _ (List.mem_map.mpr ⟨d, hd, rfl⟩)]
  rfl

open FiniteGuarded.Staged in
@[noinline] private def cachedBlock {n : Nat} {Γ : List (String × Ty)} {ks : List (Fin n)}
    {r : FiniteGuarded.TermMatrix n} (b : Block Γ ks r) (m : Model) (v : FiniteGuarded.BoolMatrix n) : Model × Unit :=
  let cells := valuation b.names ks v
  (fun x => match cells.lookup x with | some z => .bool z | none => m x, ())

private theorem cachedBlock_eq {n : Nat} {Γ : List (String × Ty)} {ks : List (Fin n)}
    {r : FiniteGuarded.TermMatrix n} (b : FiniteGuarded.Staged.Block Γ ks r)
    (m : Model) (v : FiniteGuarded.BoolMatrix n) : (cachedBlock b m v).1 = b.extend m v := rfl

open CatSmt.Staged.Ordinary in
private def populate {n : Nat} {ι : CatSmt.Inputs n} : {s : State n} → {is : List Instruction} →
    Trace ι s is → Model → IO Model
  | _, _, .done _, ρ => pure ρ
  | s, _, .step (i := i) b tail, ρ => do
    let matrix := fun a z => (i.input ι s a z).eval s.context.decls ρ == some (.bool true)
    populate tail (snapshot b.decls (cachedBlock b ρ matrix).1).1

-- All generated identifiers use the unquoted ASCII subset of simple
-- SMT-LIB symbols. No caller-controlled prefix is serialized here.
private def simpleName (s : String) : Bool :=
  let letter := fun c : Char => 'a' ≤ c && c ≤ 'z'
  match s.toList with
  | [] => false
  | c :: rest => "cat_".isPrefixOf s && letter c &&
      rest.all (fun x => letter x || x == '_' || ('0' ≤ x && x ≤ '9'))

private def stagedControl : BodyRead.Wrapper.Control :=
  ⟨{ resultSeq := [.loc location], save := [.label .return_] },
    sym 12 "result", sym 12 "result use", converter,
    sym 13 "run label", sym 13 "save label", sym 14 "saved", sym 14 "saved use", location⟩

private def stagedFile : TypedFile :=
  let f := readFile readGlobal
  { f with funs := f.funs.insert reader (.procedure location none (.loaded .integer) []
      (stagedControl.typedBody (loadBody readGlobal))) }

private structure StagedFixture where
  wrapped : BodyRead.Wrapper.Prepared stagedFile converter readName observed ambient
  q : Profile wrapped.inner 4
  cat : Staged.Compiled q
  store : Fin (Rows wrapped.inner 4)
  read : Fin (Rows wrapped.inner 4)

private abbrev StagedFixture.g (f : StagedFixture) := f.wrapped.inner

private def stagedFixture : Option StagedFixture := do
  let w ← BodyRead.Wrapper.prepare stagedFile converter readName observed 22 ambient
  let [_, store, read] := Cat.vertices (Rows w.inner 4) | none
  let q ← profile w.inner 4
  let cat ← (Staged.compile q).toOption
  return ⟨w, q, cat, store, read⟩

private def checkReport (f : StagedFixture) (m : Model) : Bool := Id.run do
  let p := f.g.preexec 4
  if h : (List.finRange (ids p).length).all (fun i =>
      let v := WitnessSmt.readInt m (WitnessSmt.name i.val)
      decide (0 ≤ v ∧ v < (ids p).length)) = true then
    have hm : @WitnessSmt.InRange (ids p).length m := fun i =>
      of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    let w := WitnessSmt.decode m hm
    let z := WitnessSmt.readInt m BodyRead.Smt.readName
    let .ok (.execution view) := GenericExtraction.Cached.extract p () (f.q.candidate w z) false | return false
    let derivedOK := match view.derived with
      | [(.prim .addr, []), (.prim .data, [])] => true
      | _ => false
    return w.rf f.read == f.store && z == 17 &&
      view.preexec == ⟨[⟨21, 4, .store .na⟩, ⟨22, 4, .load .na⟩], [4], [(21, 22)], []⟩ &&
      view.witness == ⟨[(21, 22)], [], []⟩ && view.blocking == ⟨[20, 21, 22], [(21, 22)], [(20, 21)]⟩ &&
      derivedOK && view.ub == [("race", [])] && view.raceFree
  else return false

open Staged.ExecutionV1 in
private def checkUpstream (f : StagedFixture) (m : Model) (hm : (Staged.script f.q f.cat).Holds m) :
    Except String Unit := do
  let raw := include_str "fixtures/global-reader-execution-v1.jsonl"
  let singleton ← decode raw
  let branch ← decode (include_str "fixtures/global-reader-branch-execution-v1.jsonl")
  let names : Renaming := ⟨[(0,20), (1,21), (2,22)], [(0,4)]⟩
  let graph := fun up names => compareGraph f.q f.cat m hm up names 17
  graph singleton names
  graph {singleton with actions := singleton.actions.map fun a => {a with address := a.address + 100}} names
  let splitAddress := { singleton with actions := singleton.actions.map fun a =>
    if a.id == 2 then {a with address := a.address + 1} else a }
  let wrongValue := { singleton with actions := singleton.actions.map fun a =>
    if a.id == 0 then {a with value := some 17} else a }
  let mustReject := [({singleton with co := []}, names), ({singleton with rf := [(0,2)]}, names),
    ({singleton with po := []}, names), ({singleton with sameLoc := []}, names),
    ({singleton with result := 18}, names), (splitAddress, names), (wrongValue, names),
    (singleton, {names with events := [(0,20), (1,22), (2,21)]})]
  unless mustReject.all (fun (up, ids) => (graph up ids).toOption.isNone) do
    throw "out-of-profile graph or renaming was accepted"
  let .error "event bijection" := graph branch names
    | throw "the branch should first differ at the event carrier"
  unless (decode (raw ++ raw)).toOption.isNone &&
    (decode (raw.replace "\"version\":1" "\"version\":2")).toOption.isNone &&
    (decode (raw.replace "\"version\":1" "\"version\":1,\"version\":1")).toOption.isNone do
    throw "out-of-profile or ambiguous envelope was accepted"

private def stagedRegression : IO Bool := do
  let some f := stagedFixture | return false
  let w : WitnessSmt.Choices (Rows f.g 4) := ⟨fun i => if i == f.read then f.store else i, fun i => i.val⟩
  let original := encode w 17
  let m ← populate f.cat.trace original
  let script := Staged.script f.q f.cat
  let base := declarations (Rows f.g 4)
  let newDecls := script.decls.drop base.length
  let cell := CatSmt.Staged.Ordinary.numbered "cat" 0 (0, f.store, f.read)
  let damaged : Model := fun x => if x == cell then .bool (m x != .bool true) else m x
  -- `Script.Holds` actually interprets all assertions, not cached verdicts.
  if hm : script.Holds m then
    if let .error e := checkUpstream f m hm then throw (IO.userError e)
  else return false
  return script.wellFormed && f.cat.trace.checks.length == 5 &&
    !newDecls.isEmpty && newDecls.all (simpleName ∘ Prod.fst) &&
    base.all (fun d => m d.1 == original d.1) &&
    m cell == .bool true && !decide (script.Holds damaged) &&
    f.cat.trace.final.definitions.any (fun t => t.eval script.decls damaged == some (.bool false)) &&
    (Staged.localAssertions f.q).all (fun t => t.eval script.decls damaged == some (.bool true)) && checkReport f m

public structure SolverSample where
  script : Script
  excludesLiteral : Script
  checkReport : Model → Bool
  checkUpstream : (m : Model) → script.Holds m → Except String Unit

/-- The opt-in solver driver uses the very same checked fixture and report test.
Its script deliberately does not fix irrelevant choices using the canonical model. -/
public def solverSample : Option SolverSample := do
  let f ← stagedFixture
  let script := Staged.script f.q f.cat
  let eq := WitnessSmt.bin .eq (.var BodyRead.Smt.readName) (.int 17)
  let deny := Term.app .not (.cons eq .nil)
  return ⟨script, ⟨script.cmds.dropLast ++ [.assert deny, .checkSat]⟩, checkReport f, checkUpstream f⟩

#eval do
  unless ← stagedRegression do
    throw (IO.userError "the complete staged global-reader script regression failed")
  let some sample := solverSample | throw (IO.userError "cannot prepare the staged solver fixture")
  unless (Exchange.request sample.script true).isSome && (Exchange.request sample.excludesLiteral false).isSome do
    throw (IO.userError "the staged fixture did not round-trip through the SMT-LIB byte reader")

end Silmaril.Tests.Cerberus.BmcGlobalScalarInit
