module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
import Silmaril.Cerberus.Core.BoundSequence.Thms
public import Silmaril.Cerberus.Core.Run.Defs
import Silmaril.Compiler.Core.Verified.ConvInt.Thms
import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms

namespace Tests.Cerberus.GlobalReaderWrapper
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit
open Silmaril.Compile.Core.Verified (ConvInt.specifiedInt_reaches ConvInt.isConvLoadedInt)

private def sym (n : Nat) (display : String) : Sym := ⟨⟨[]⟩, n, .id display⟩
private def global := sym 483 "g"
private def returnLabel := sym 487 "ret_487"
private def pointer := sym 488 "a_488"
private def result := sym 489 "a_489"
private def saved := sym 490 "a_490"
-- Empty digest, id 6 in the pinned cast-narrow runtime document.
private def convert := sym 6 "conv_loaded_int"
private def intTy : Ctype := intType []
private def loadedInt : BaseType := .loaded .integer
private def discard : Pattern Sym := .mk [] (.base (none, .unit))
private def resultPat : Pattern Sym := .mk [] (.base (some result, loadedInt))
private def loc : Loc := .unknown

-- The syntax is shared by the typed fixture and the dynamics instance below.
-- Only pure-expression type payloads vary, not constructors, labels or sequencing.
private def inner {b : Type} (pointerTy ctypeTy : b) (pureAnn loadAnn : List Annot := []) :
    Expr Codec.wireModel Unit b Sym :=
  .mk [] (.wseq (.mk [] (.base (some pointer, .object .pointer)))
    (.mk pureAnn (.pure (.mk [] pointerTy (.sym global))))
    (.mk loadAnn (.action (.mk .pos (.mk loc () (.load
      (.mk [] ctypeTy (.val (.ctype intTy))) (.mk [] pointerTy (.sym pointer)) .na))))))

private def conversion {b : Type} (ctypeTy intValueTy : b) : Pexpr Codec.wireModel b Sym :=
  .mk [] intValueTy (.call (.sym convert)
    [.mk [] ctypeTy (.val (.ctype intTy)), .mk [] intValueTy (.sym result)])

private def transfer {b : Type} (ctypeTy intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk [] (.run () returnLabel [conversion ctypeTy intValueTy])

private def savedBody {b : Type} (intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk [] (.pure (.mk [] intValueTy (.sym saved)))

private def pureUnit {b : Type} (unitTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk [] (.pure (.mk [] unitTy (.val .unit)))

private def saveReturn {b : Type} (intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk [.label .return_] (.save (returnLabel, loadedInt)
    [(saved, ((loadedInt, some (intTy, .value)), .mk [.std "§6.9.1#12"] intValueTy
      (.undef loc .UB088_reached_end_of_function)))] (savedBody intValueTy))

private def control : BodyRead.Wrapper.Control :=
  ⟨{ save := [.label .return_], fallback := [.std "§6.9.1#12"] },
   result, result, convert, returnLabel, returnLabel, saved, saved, loc⟩

private def wrapper {b : Type} (pointerTy ctypeTy intValueTy unitTy : b) : Expr Codec.wireModel Unit b Sym :=
  control.body (inner pointerTy ctypeTy) ctypeTy intValueTy unitTy

private def outerFrames (env : Env) (k : List Frame) : List Frame :=
  .strongBind discard (pureUnit ()) env :: .strongBind discard (saveReturn ()) env :: k

private def typedReadG : FunDecl Codec.wireModel BaseType Unit :=
  .procedure loc none loadedInt [] (wrapper (.object .pointer) .ctype loadedInt .unit)

-- The existing BMC checker recognizes the inner weak load, not the procedure body.
example : BodyRead.Load.body
    ⟨loc, none, [], [], [], [], [], global, pointer, loc, [], [], [], pointer⟩ =
    inner (.object .pointer) .ctype := rfl

example : ∃ e, typedReadG = .procedure loc none loadedInt [] e ∧
    e ≠ inner (.object .pointer) .ctype := ⟨_, rfl, by intro h; cases h⟩

example : saves (wrapper () () () ()) = [(returnLabel, [saved], savedBody ())] := rfl

private def reader := sym 485 "read_g"
private def wrappedFile (decl : FunDecl Codec.wireModel BaseType Unit := typedReadG) : TypedFile :=
  ⟨none, .normal, ∅, ∅, ∅, [], Map.ofList [(reader, decl)], ∅,
   Map.ofList [(reader, (loc, ⟨[]⟩, intTy, [], false, true))], ∅, ∅⟩

-- The recognizer uses exactly the typed syntax whose Unit-payload instance
-- is used by the operational proof and captured-runtime regression below.
private def selectedShape : BodyRead.Wrapper.Shape :=
  ⟨control, ⟨loc, none, [], [], [], [], [], global, pointer, loc, [], [], [], pointer⟩⟩

example : BodyRead.Wrapper.select (wrappedFile typedReadG) convert reader = some selectedShape := rfl
example : selectedShape.dynamics = wrapper () () () () := rfl

-- The scope does not discard location annotations. A focused change is
-- rejected by the constant-location premise; a repeated location is accepted.
#guard
  let c := { control with ann := { control.ann with transfer := [.expr, .loc (.other "return")] } }
  let s := { selectedShape with control := c }
  s.returnLocations { currentLocation := .other "return" } &&
    !s.returnLocations { currentLocation := .other "load" }

example : BodyRead.select (wrappedFile typedReadG) reader = none := rfl

private def withBody (body : Body) : TypedFile :=
  wrappedFile (.procedure loc none loadedInt [] body)

#guard Id.run do
  let load := inner (.object .pointer) .ctype
  let accepts := fun b => (BodyRead.Wrapper.select (withBody b) convert reader).isSome
  let typed := fun (c : BodyRead.Wrapper.Control) => c.typedBody load
  let use := sym 489 "result at use"
  let annotated := { control with argument := use, ann := { control.ann with transfer := [.expr] } }
  let retained := match BodyRead.Wrapper.select (withBody (typed annotated)) convert reader with
    | some shape => shape.control.argument.description == use.description && shape.control.ann.transfer == [.expr]
    | none => false
  return accepts (typed control) && retained &&
    !accepts (typed { control with argument := pointer }) &&
    !accepts (typed { control with runLabel := sym 987 "wrong label" }) &&
    !accepts (typed { control with returned := result }) &&
    !accepts (typed { control with converter := sym 1 "conv_loaded_int" }) &&
    !accepts (control.typedBody (.mk [] (.bound load))) &&
    (BodyRead.Wrapper.select { wrappedFile typedReadG with stdlib := Map.ofList [(reader, typedReadG)] }
      convert reader).isNone &&
    (match typed control with
      | .mk a (.sseq p lhs rhs) => !accepts (.mk a (.wseq p lhs rhs))
      | _ => false) &&
    -- The fall-through subtree is validated even though run bypasses it.
    (match typed control with
      | .mk a (.sseq p lhs (.mk sa (.save lbl [(s, (bt, _))] body))) =>
          !accepts (.mk a (.sseq p lhs (.mk sa (.save lbl
            [(s, (bt, .mk [] (.loaded .integer) (.sym saved)))] body))))
      | _ => false)

-- The two outer strong sequences remain on the stack up to the label transfer.
private theorem enter (file : Program) (labels : Labels) (m : Mem.Concrete.State) (env : Env) (k : List Frame) :
    let first : EE := .mk [] (.bound (inner () ()))
    let tail := transfer () ()
    let bind : EE := .mk [] (.sseq resultPat first tail)
    let prelude : EE := .mk [] (.sseq discard bind (pureUnit ()))
    let withSave := Frame.strongBind discard (saveReturn ()) env :: k
    let outer := outerFrames env k
    let frame := Frame.strongBind resultPat tail env
    request file labels ⟨.effectExpr (wrapper () () () ()) env, k, m⟩ =
      .next (.effectExpr prelude env) withSave ∧
    request file labels ⟨.effectExpr prelude env, withSave, m⟩ = .next (.effectExpr bind env) outer ∧
    request file labels ⟨.effectExpr bind env, outer, m⟩ = .next (.effectExpr first env) (frame :: outer) ∧
    request file labels ⟨.effectExpr first env, frame :: outer, m⟩ =
      .next (.effectExpr (inner () ()) env) (BoundSequence.frames resultPat tail env outer) :=
  ⟨BoundSequence.enterStrong .., BoundSequence.enterStrong ..,
    BoundSequence.enterStrong .., BoundSequence.enterBound ..⟩

-- The weak load still resolves the global in the original environment and
-- the private pointer in the child environment under the two new frames.
private theorem operands (file : Program) (labels : Labels) (m : Mem.Concrete.State) (env : Env) (k : List Frame)
    (ptr : Mem.Concrete.Pointer) (hGlobal : env.lookup global = some (.object (.pointer ptr))) :
    let outer := BoundSequence.frames resultPat (transfer () ()) env k
    let v : Val := .object (.pointer ptr)
    let pat : Pattern Sym := .mk [] (.base (some pointer, .object .pointer))
    let pureGlobal : PE := .mk [] () (.sym global)
    let ty : PE := .mk [] () (.val (.ctype intTy))
    let pp : PE := .mk [] () (.sym pointer)
    let action : EE := .mk [] (.action (.mk .pos (.mk loc () (.load ty pp .na))))
    let bind := Frame.effectBind pat action env :: outer
    let child := extendEnv [(pointer, v)] env
    let op := Prim.memory .load
    request file labels ⟨.effectExpr (inner () ()) env, outer, m⟩ =
      .next (.effectExpr (.mk [] (.pure pureGlobal)) env) bind ∧
    request file labels ⟨.effectExpr (.mk [] (.pure pureGlobal)) env, bind, m⟩ =
      .next (.pureExpr pureGlobal env) (.diagnosticLocation m.currentLocation :: bind) ∧
    request file labels ⟨.pureExpr pureGlobal env, .diagnosticLocation m.currentLocation :: bind, m⟩ =
      .next (.value v) (.diagnosticLocation m.currentLocation :: bind) ∧
    request file labels ⟨.value v, .diagnosticLocation m.currentLocation :: bind, m⟩ =
      .next (.value v) bind ∧
    request file labels ⟨.value v, bind, m⟩ = .next (.effectExpr action child) outer ∧
    request file labels ⟨.effectExpr action child, outer, m⟩ =
      .next (.pureExpr ty child) (.arguments op [] [pp] child :: outer) ∧
    request file labels ⟨.pureExpr ty child, .arguments op [] [pp] child :: outer, m⟩ =
      .next (.value (.ctype intTy)) (.arguments op [] [pp] child :: outer) ∧
    request file labels ⟨.value (.ctype intTy), .arguments op [] [pp] child :: outer, m⟩ =
      .next (.pureExpr pp child) (.arguments op [.ctype intTy] [] child :: outer) ∧
    request file labels ⟨.pureExpr pp child, .arguments op [.ctype intTy] [] child :: outer, m⟩ =
      .next (.value v) (.arguments op [.ctype intTy] [] child :: outer) ∧
    request file labels ⟨.value v, .arguments op [.ctype intTy] [] child :: outer, m⟩ =
      .next (.apply op [.ctype intTy, v]) outer := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [inner, request]
    rw [requestAux.eq_def]
    simp [awaitsScheduling, arguments, matchPattern, runtimeValue, hGlobal, extendEnv, Map.lookup_insert]

-- Once the positive load's operands have resolved and memory has returned a
-- signed int, the actual machine emits Load and binds that very value for run.
private theorem loadRequests (file : Program) (labels : Labels) (m m' : Mem.Concrete.State) (env : Env) (k : List Frame)
    (ptr : Mem.Concrete.Pointer) (id addr size z : Int)
    (hLoad : Mem.Concrete.loadTyped ⟨file.tagDefs, m.enumTypes⟩ m intTy ptr =
      .ok (.integer (.signed .int) z, m'))
    (hAccess : Mem.Concrete.accessTyped ⟨file.tagDefs, m.enumTypes⟩ m intTy ptr = .ok (id, addr, size)) :
    let v : Val := .loaded (.specified (.integer z))
    let annotation : Frame := .annotations
      [⟨k.findSome? (fun | .excluded n => some n | _ => none), [], false, addr, size⟩]
    let stack := BoundSequence.frames resultPat (transfer () ()) env k
    request file labels ⟨.apply (.memory .load) [.ctype intTy, .object (.pointer ptr)], stack, m⟩ =
      .memory "Load" m' (.value v) (annotation :: stack) ∧
    request file labels ⟨.value v, annotation :: stack, m'⟩ = .next (.value v) stack.tail ∧
    request file labels ⟨.value v, stack.tail, m'⟩ =
      .next (.effectExpr (transfer () ()) (extendEnv [(result, v)] env)) k := by
  exact ⟨BoundSequence.load file labels m m' intTy ptr _ resultPat (transfer () ()) env k id addr size hLoad hAccess,
    BoundSequence.finishBound .., BoundSequence.finishStrong _ _ _ _ _ _ _ _ _ rfl⟩

-- Erun first evaluates the actual conversion expression; it cannot be
-- replaced by a transfer of the unconverted load result.
private theorem startTransfer (file : Program) (labels : Labels) (m : Mem.Concrete.State) (env : Env) (k : List Frame) :
    request file labels ⟨.effectExpr (transfer () ()) env, k, m⟩ =
      .next (.pureExpr (conversion () ()) env) (.runLabel returnLabel [] [] env :: k) := by
  simp only [transfer, request]
  rw [requestAux.eq_def]
  simp [awaitsScheduling]

-- This starts *after* evaluation of the conversion argument. The nearest
-- procedure boundary supplies the label; run does not evaluate the save default.
private theorem finishTransfer (file : Program) (labels localLabels : Labels) (m : Mem.Concrete.State)
    (outerEnv runEnv : Env) (k : List Frame) (converted : Val)
    (target : localLabels.lookup returnLabel = some ([saved], savedBody ())) :
    let boundary := Frame.procedureReturn localLabels :: k
    let returned := extendEnv [(saved, converted)] runEnv
    request file labels ⟨.value converted,
      .runLabel returnLabel [] [] runEnv :: outerFrames outerEnv boundary, m⟩ =
      .next (.effectExpr (savedBody ()) returned) boundary ∧
    request file labels ⟨.effectExpr (savedBody ()) returned, boundary, m⟩ =
      .next (.pureExpr (.mk [] () (.sym saved)) returned) (.diagnosticLocation m.currentLocation :: boundary) ∧
    request file labels ⟨.pureExpr (.mk [] () (.sym saved)) returned,
      .diagnosticLocation m.currentLocation :: boundary, m⟩ =
      .next (.value converted) (.diagnosticLocation m.currentLocation :: boundary) ∧
    request file labels ⟨.value converted, .diagnosticLocation m.currentLocation :: boundary, m⟩ =
      .next (.value converted) boundary ∧
    request file labels ⟨.value converted, boundary, m⟩ = .next (.value converted) k := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [request, outerFrames]
    rw [requestAux.eq_def]
    simp [awaitsScheduling, requestJump, hasBoundary, jump, jumpDestination, procedureContext, target]
  all_goals
    simp only [request, savedBody]
    rw [requestAux.eq_def]
    simp [awaitsScheduling, extendEnv, Map.lookup_insert]

private def installed : Labels := Map.ofList (saves (wrapper () () () ())).reverse

private theorem installedTarget : installed.lookup returnLabel = some ([saved], savedBody ()) := rfl

local macro "advance " h:term : tactic =>
  `(tactic| refine (PureEval.next_reaches (by intro o eq; cases eq) $h).trans ?_)

-- The conversion runs with the extended environment on the runLabel frame;
-- the original environment is still in the two pending strong frames.
private theorem returnReach (file : Program) (labels : Labels) (m : Mem.Concrete.State)
    (env : Env) (k : List Frame) (z lo hi : Int)
    (checked : ConvInt.isConvLoadedInt file convert = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m) (.signed .int) = some (lo, hi))
    (fits : lo ≤ z ∧ z ≤ hi) :
    let v : Val := .loaded (.specified (.integer z))
    let runEnv := extendEnv [(result, v)] env
    PureEval.Reaches file labels
      ⟨.effectExpr (transfer () ()) runEnv, outerFrames env (.procedureReturn installed :: k), m⟩
      ⟨.value v, k, m⟩ := by
  dsimp only
  advance (startTransfer file labels m _ _)
  refine (ConvInt.specifiedInt_reaches (tyAnn := []) _ m checked bounds fits ?_).trans ?_
  · exact .cons .val (.cons (.sym (by simp [extendEnv, Map.lookup_insert])) .nil)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := finishTransfer file labels installed m env _ k _ installedTarget
  advance h₁
  advance h₂
  advance h₃
  advance h₄
  exact PureEval.next_reaches (by intro o eq; cases eq) h₅

-- Compose entry, the labelled load and the return, with no runtime identity
-- stub. This starts after global initialization and stops at the caller.
private theorem wrapperReach (file : Program) (labels : Labels) (m m' : Mem.Concrete.State)
    (env : Env) (k : List Frame) (ptr : Mem.Concrete.Pointer) (id addr size z lo hi : Int)
    (globalBound : env.lookup global = some (.object (.pointer ptr)))
    (read : Mem.Concrete.loadTyped ⟨file.tagDefs, m.enumTypes⟩ m intTy ptr = .ok (.integer (.signed .int) z, m'))
    (access : Mem.Concrete.accessTyped ⟨file.tagDefs, m.enumTypes⟩ m intTy ptr = .ok (id, addr, size))
    (checked : ConvInt.isConvLoadedInt file convert = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m') (.signed .int) = some (lo, hi))
    (fits : lo ≤ z ∧ z ≤ hi) :
    PureEval.Reaches file labels
      ⟨.effectExpr (wrapper () () () ()) env, .procedureReturn installed :: k, m⟩
      ⟨.value (.loaded (.specified (.integer z))), k, m'⟩ := by
  let outer := outerFrames env (.procedureReturn installed :: k)
  obtain ⟨a, b, c, d⟩ := enter file labels m env (.procedureReturn installed :: k)
  advance a
  advance b
  advance c
  advance d
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀⟩ := operands file labels m env outer ptr globalBound
  advance p₁
  advance p₂
  advance p₃
  advance p₄
  advance p₅
  advance p₆
  advance p₇
  advance p₈
  advance p₉
  advance p₁₀
  obtain ⟨load, pop, bind⟩ := loadRequests file labels m m' env outer ptr id addr size z read access
  let stack := BoundSequence.frames resultPat (transfer () ()) env outer
  let accesses : List Access :=
    [⟨outer.findSome? (fun | .excluded n => some n | _ => none), [], false, addr, size⟩]
  have transition : Step file labels
      ⟨.apply (.memory .load) [.ctype intTy, .object (.pointer ptr)], stack, m⟩ (.memory "Load")
      ⟨.value (.loaded (.specified (.integer z))), .annotations accesses :: stack, m'⟩ := by
    apply Step.respond (by intro o eq; cases eq)
    rw [load]
    exact .memory
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨.memory "Load", transition⟩) ?_
  advance pop
  advance bind
  exact returnReach file labels m' env k z lo hi checked bounds fits

private def initializerTailLocation := Loc.point "global-reader.c" 1 11

private def withInitializer (typed : TypedFile) (z : Int) : TypedFile :=
  let empty : Annotations := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], []⟩
  let a := {empty with
    create := [.loc (Loc.point "global-reader.c" 1 1)]
    store := [.loc (Loc.point "global-reader.c" 1 9)]
    pureReturn := [.loc initializerTailLocation]}
  let ptrBind := sym 501 "global allocation"
  let valBind := sym 502 "global initializer"
  let s : Selected := ⟨global, [], ⟨a, loc, loc, loc, global, ptrBind, valBind,
    ptrBind, valBind, ptrBind, convert, z⟩⟩
  let signature : FunDecl Codec.wireModel BaseType Unit :=
    .function loadedInt [(sym 503 "ctype argument", .ctype), (valBind, loadedInt)] (.mk [] loadedInt (.sym valBind))
  {typed with globs := [s.declaration], stdlib := typed.stdlib.insert convert signature}

/-- Run the composed fixture against the decoded runtime, not the BMC pretty
print or a surrogate converter. Construct memory independently of the C front end. -/
public def checkCaptured (file : Program) : IO Unit := do
  let seed : Mem.Concrete.State := { nextId := 6, lastAddress := 109 }
  let other : Mem.Concrete.State :=
    {nextId := 9, lastAddress := 339, allocations := Map.ofList [(8, {base := 400, size := 4})]}
  let lvalueLoc := Loc.point "global-reader.c" 5 12
  let loadLoc := Loc.point "global-reader.c" 5 5
  let located := withBody (control.typedBody (inner (.object .pointer) .ctype [.loc lvalueLoc] [.loc loadLoc]))
  let prepare := fun typed mem readId =>
    Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.prepare typed convert reader file mem ∅ 20 21 readId
  for z in ([17, -7, -2147483648, 2147483647] : List Int) do
    for (typed, mem, addr, expected) in
        [(wrappedFile typedReadG, seed, (104 : Int), initializerTailLocation), (located, other, 332, loadLoc)] do
      let some p := prepare (withInitializer typed z) mem 22
        | throw <| IO.userError s!"global reader: allocation-derived preparation failed for {z}"
      unless p.id == mem.nextId && p.addr == addr &&
          p.reader.inner.global.observed.allocation == p.id.toNat &&
          p.reader.inner.global.observed.base.index == addr do
        throw <| IO.userError "global reader: observations differ from local allocation"
      let some profile := BodyRead.Smt.profile p.reader.inner 3
        | throw <| IO.userError "global reader: bad allocation-derived same-location profile"
      unless (BodyRead.Smt.Staged.compile profile).isOk do
        throw <| IO.userError "global reader: could not compile staged profile"
      let source := p.source.shape
      let converted := run file ∅ 10000
        ⟨.pureExpr (.mk source.ann.convert () (.call (.sym source.converter) p.conversionArgs)) p.conversionEnv,
          [], p.created⟩
      match converted.ending with
      | some (.defined (.loaded (.specified (.integer n)))) =>
        unless n == z do throw <| IO.userError "global reader: initializer conversion disagreed with store"
      | _ => throw <| IO.userError "global reader: initializer conversion failed"
      let some executed := Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.execute p 10000
        | throw <| IO.userError "global reader: actual initializer did not produce Create, Store and a valid footprint"
      unless executed.memory.currentLocation == initializerTailLocation do
        throw <| IO.userError "global reader: initializer diagnostic focus did not reach the pure tail"
      let selected := p.reader.shape
      let initialized := executed.memory
      let env := BodyRead.entryEnv p.reader.inner.global ∅
      let check := run file ∅ 10000 (selected.entryState env [] initialized)
      let actions := check.actions.filterMap (fun | .memory name => some name | _ => none)
      unless actions == ["Load"] do
        throw <| IO.userError s!"global reader: expected only Load, got {actions}"
      unless (selected.loadMemory initialized).currentLocation == expected &&
          check.finalState.memory.currentLocation == expected && check.finalState.memory.lastUsed == some p.id do
        throw <| IO.userError "global reader: actual or predicted load location differs"
      match check.ending with
      | some (.defined (.loaded (.specified (.integer returned)))) =>
        unless returned == z do
          throw <| IO.userError s!"global reader: returned {returned}, expected {z}"
        IO.println s!"captured runtime: Create; Store; Load; returned specified({z}) at {locationText expected}"
      | _ => throw <| IO.userError s!"global reader: expected specified signed-int return {z}"
  let good := withInitializer located (-7)
  let some inRange := prepare good seed 22
    | throw <| IO.userError "global reader: could not prepare the signed-int range control"
  unless (Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.execute inRange 3).isNone do
    throw <| IO.userError "global reader: accepted a fuel-truncated initializer trace"
  for z in ([-2147483649, 2147483648] : List Int) do
    unless (prepare (withInitializer located z) seed 22).isNone do
      throw <| IO.userError s!"global reader: accepted out-of-range initializer {z}"
    match Mem.Concrete.storeTyped (PureEval.tagsOf file inRange.created) inRange.created intTy
        (.allocated inRange.id inRange.addr) (.integer (.signed .int) z) with
    | .ok _ => throw <| IO.userError s!"global reader: accepted out-of-range typed store {z}"
    | .error _ => pure ()
  let used : Mem.Concrete.Allocation := {base := 200, size := 4}
  let badRuntime := {file with stdlib := ∅}
  unless (Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.prepare
      good convert reader badRuntime seed ∅ 20 21 22).isNone && (prepare located seed 22).isNone &&
      (prepare {good with globs := good.globs ++ good.globs} seed 22).isNone &&
      (prepare good seed 21).isNone &&
      (prepare good {seed with lastAddress := 4} 22).isNone &&
      (prepare good {seed with nextId := -1} 22).isNone &&
      (prepare good {seed with dead := [seed.nextId]} 22).isNone &&
      (prepare good {seed with allocations := seed.allocations.insert seed.nextId used} 22).isNone &&
      (prepare good {seed with allocations := seed.allocations.insert 2 {used with base := 104}} 22).isNone do
    throw <| IO.userError "global reader: accepted an unsupported source, action ID or allocator seed"
  IO.println "allocation-derived preparation rejected unsupported source, action IDs, bounds and seeds"

end Tests.Cerberus.GlobalReaderWrapper
