module

meta import tests.cerberus.BmcLifetimeTyped
meta import tests.cerberus.BmcLifetimeSpineSample
meta import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Core.Run.Thms
meta import Silmaril.Cerberus.Mem.InitializedInt.Thms
meta import Silmaril.Compiler.Core.Verified.ConvInt.Thms

/-! Execute the lifetime probe's initialized global and actual reader through
the defined Raw return. BMC operand origins are compared separately. -/

namespace CerberusLifetimeOrigins

open Silmaril Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit
open Bmc.GlobalScalarInit.TypedProfile
open Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Compile.Core.Verified.ConvInt (isConvLoadedInt)
open Silmaril.TaggedCodec

private meta def erasePure : Nat → Pure → Option PE
  | 0, _ => none
  | n + 1, e@(.mk ann _ node) => match node with
    | .case_ scrut alts => do
      return .mk ann () (.case_ (← erasePure n scrut)
        (← alts.mapM fun (pat, rhs) => do return (pat, ← erasePure n rhs)))
    | .ctor ctor args => return .mk ann () (.ctor ctor (← args.mapM (erasePure n)))
    | .undef loc ub => some (.mk ann () (.undef loc ub))
    | _ => Initializer.erasePure e

/-- Keep the whole reader context, even though the later actions and return
are not evaluated. Only pure-expression type payloads are erased. -/
private meta def eraseReader : Nat → Body → Option EE
  | 0, _ => none
  | n + 1, e@(.mk ann node) => match node with
    | .sseq pat l r => return .mk ann (.sseq pat (← eraseReader n l) (← eraseReader n r))
    | .wseq pat l r => return .mk ann (.wseq pat (← eraseReader n l) (← eraseReader n r))
    | .bound inner => return .mk ann (.bound (← eraseReader n inner))
    | .action (.mk .pos (.mk loc () (.load ty ptr .na))) =>
      return .mk ann (.action (.mk .pos (.mk loc () (.load (← erasePure n ty) (← erasePure n ptr) .na))))
    | .action (.mk .pos (.mk loc () (.kill (.static ty) ptr))) =>
      return .mk ann (.action (.mk .pos (.mk loc () (.kill (.static ty) (← erasePure n ptr)))))
    | .run () target args => return .mk ann (.run () target (← args.mapM (erasePure n)))
    | .save label args next => do
      let args ← args.mapM fun (symbol, ty, rhs) => do return (symbol, ty, ← erasePure n rhs)
      return .mk ann (.save label args (← eraseReader n next))
    | _ => Initializer.erase e

private meta def decode (runtime : Program) (text : String) : Option (Program × Sym × Sym × Sym) := do
  let wire ← Formats.SExpEncoding.parseTagged? text
  let [.atom "1", pin, g, r, conv] ← fields "$bmc_lifetime_origin" wire | none
  if (← Codec.str.dec pin) != commit then none else
  let (global, .definition ty body) ← decodeGlobal (← CerberusLifetimeTyped.project 64 g) | none
  let (loadedConv, .function convResult convParams converter) ← decodeDecl (← CerberusLifetimeTyped.project 64 conv) | none
  let [rname, rdecl] ← fields "$tuple" (← CerberusLifetimeTyped.project 64 r) | none
  let reader ← Codec.sym.dec rname
  let [loc, marker, result, params, bodyR] ← fields "Proc" rdecl | none
  let [] ← fields "$list" params | none
  let .loaded .integer ← Codec.baseType.dec result | none
  let loc ← Codec.loc.dec loc
  let marker ← (Codec.option Codec.nat).dec marker
  let r ← CerberusLifetimeTyped.body 64 bodyR
  let .mk _ (.sseq _ (.mk _ (.sseq _ localScope _)) _) := r | none
  let .mk _ (.sseq (.mk _ (.base (some localBinder, .object .pointer))) create _) := localScope | none
  let .mk _ (.action (.mk .pos (.mk _ () (.create _ _ (.source _ [owner, localName]))))) := create | none
  let gShape ← readBody body
  if gShape.owner.key != global.key || owner.key != reader.key || localName.key != localBinder.key then none else
  let globalBody ← Initializer.erase body
  let rawReader ← eraseReader 64 r
  let rawConv ← erasePure 64 converter
  let f : Program := ⟨none, .normal, ∅,
    runtime.stdlib.insert loadedConv (.function convResult convParams rawConv),
    runtime.impl, [(global, .definition ty globalBody)],
    Map.ofList [(reader, .procedure loc marker (.loaded .integer) [] rawReader)], ∅, ∅, ∅, ∅⟩
  if !isConvLoadedInt f loadedConv then none else
    return (f, global, reader, localBinder)

private meta def decodeCreates (text : String) (global reader localBinder : Sym) : Option (Int × Int) := do
  let wire ← Formats.SExpEncoding.parseTagged? text
  let [.atom "1", pin, g, l] ← fields "$bmc_lifetime_creates" wire | none
  if (← Codec.str.dec pin) != commit then none else
  let readRow := fun (w : Wire) (root : Sym) (steps : List Nat) (owners : List Sym) (uid alloc : Nat) => do
    let [s, p, ss, u, a] ← fields "create" w | none
    let r ← Codec.sym.dec (← CerberusLifetimeTyped.project 32 s)
    let p ← (Codec.list Codec.nat).dec p
    let names ← (Codec.list Codec.sym).dec (← CerberusLifetimeTyped.project 32 ss)
    let u ← Codec.nat.dec u
    let a ← Codec.nat.dec a
    if r.key == root.key && p == steps && names.map Sym.key == owners.map Sym.key && u == uid && a == alloc then
      some (a : Int)
    else none
  return (← readRow g global [0] [global] 1 1,
    ← readRow l reader [0,0,0] [reader,localBinder] 107 2)

private meta def ending : Option Outcome → String
  | some (.unsupported s) => "unsupported: " ++ s
  | some (.error s) => "error: " ++ s
  | some (.ub _ _) => "undefined behavior"
  | some (.defined _) => "returned"
  | some .aborted => "aborted"
  | none => "out of fuel"

private meta def atPath : List Nat → EE → Option EE
  | [], e => some e
  | 0 :: ps, .mk _ (.sseq _ l _) | 0 :: ps, .mk _ (.wseq _ l _) => atPath ps l
  | 1 :: ps, .mk _ (.sseq _ _ r) | 1 :: ps, .mk _ (.wseq _ _ r) => atPath ps r
  | 0 :: ps, .mk _ (.bound b) => atPath ps b
  | _, _ => none

private meta def pointerOperand (wantKill : Bool) (e : EE) : Option PE := do
  let .mk _ (.action (.mk .pos (.mk _ _ action))) := e | none
  match wantKill, action with
  | true, .kill (.static (.mk _ (.basic (.integer (.signed .int))))) ptr => some ptr
  | false, .load _ ptr .na => some ptr
  | _, _ => none

private meta def operand (wantKill : Bool) (s : State) : Option (PE × Sym × Env) := do
  let .effectExpr e env := s.control | none
  let p@(.mk _ _ (.sym key)) ← pointerOperand wantKill e | none
  return (p, key, env)

/-- The source-side paths match the nested Kill and weak-bound Load paths in
`BmcLifetimeTyped`; pre-SSA and post-SSA binder numbers need not be equal. -/
private meta def sourceOperands (body : EE) (global localBinder : Sym) : Option Sym := do
  let k ← atPath [0,0,1,1,0] body
  let .mk _ _ (.sym localRef) ← pointerOperand true k | none
  let .mk _ (.wseq (.mk _ (.base (some b, .object .pointer)))
    (.mk _ (.pure (.mk _ _ (.sym g)))) load) ← atPath [0,1,0,0,0] body | none
  let .mk _ _ (.sym ref) ← pointerOperand false load | none
  if localRef.key == localBinder.key && g.key == global.key && b.key == ref.key &&
      b.key != global.key && b.key != localBinder.key then some b else none

private meta def checkReturn (f : Program) (labels : Labels) (start : State)
    (gid ga : Int) : IO (Int × Int) := do
  let some loadFuel := (List.range 16).find? (fun n =>
    match (run f labels n start).finalState.control with
    | .apply (.memory .load) [_, _] => true
    | _ => false) | throw (IO.userError "Load arguments were not evaluated")
  let beforeLoad := run f labels loadFuel start
  unless Initializer.memoryEvents beforeLoad.actions == [] do throw (IO.userError "pre-Load trace")
  let .apply (.memory .load) [.ctype (.mk ann (.basic (.integer (.signed .int)))),
    .object (.pointer (.allocated id addr))] := beforeLoad.finalState.control |
    throw (IO.userError "resolved Load is not the signed-int read")
  unless id == gid && addr == ga do throw (IO.userError "resolved Load is not at g")
  let m := beforeLoad.finalState.memory
  let some held := Initializer.checkFootprint m id addr 17 |
    throw (IO.userError "missing footprint at resolved Load")
  have _loadValue := held.down.load ⟨f.tagDefs, m.enumTypes⟩ ann
  let .step loaded := step f labels beforeLoad.finalState | throw (IO.userError "Load step")
  let .memory "Load" := loaded.action | throw (IO.userError "expected Load label")
  let .value (.loaded (.specified (.integer read))) := loaded.after.control |
    throw (IO.userError "expected a specified integer from the Raw Load")
  unless read == 17 do throw (IO.userError "Load differs from the checked footprint")
  let isConverter := fun (s : State) => match s.control with
    | .pureExpr (.mk _ _ (.call (.sym sym) _)) _ => isConvLoadedInt f sym
    | _ => false
  let some convFuel := (List.range 80).find? (fun n => isConverter (run f labels n loaded.after).finalState) |
    throw (IO.userError "reached Load did not enter the checked return converter")
  let beforeConv := run f labels convFuel loaded.after
  let s := beforeConv.finalState
  let .pureExpr (.mk callAnn _ (.call (.sym callee)
    [.mk tyExprAnn _ (.val (.ctype (.mk tyAnn (.basic (.integer (.signed .int)))))),
     .mk argAnn _ (.sym arg)])) env := s.control | throw (IO.userError "return converter arguments")
  if checked : isConvLoadedInt f callee = true then
    match operand : env.lookup arg with
    | some (.loaded (.specified (.integer 17))) =>
      have args : PureEval.Eval f (PureEval.tagsOf f s.memory) env
          (.inr [.mk tyExprAnn () (.val (.ctype (Silmaril.Compile.Core.Verified.ConvInt.intTy tyAnn))),
                 .mk argAnn () (.sym arg)])
          (.inr [.ctype (Silmaril.Compile.Core.Verified.ConvInt.intTy tyAnn),
            .loaded (.specified (.integer 17))]) :=
        .cons .val (.cons (.sym operand) .nil)
      have _converted := Silmaril.Compile.Core.Verified.ConvInt.specifiedInt_reaches
        (ann := callAnn) (labels := labels) s.stack s.memory checked
        (Mem.Concrete.InitializedInt.bounds _) (by decide) args
      let returned := run f labels 160 s
      match returned.finalState.control with
      | .halt (.defined (.loaded (.specified (.integer n)))) =>
          unless n == read && Initializer.memoryEvents beforeConv.actions == [] &&
              Initializer.memoryEvents returned.actions == [] do
            throw (IO.userError "return differs from the footprint or includes another memory event")
          return (read, n)
      | _ => throw (IO.userError s!"Raw reader did not return a specified integer: {ending returned.ending}")
    | _ => throw (IO.userError "return converter did not receive the reached Load value")
  else throw (IO.userError "unchecked return converter")

private meta def input := include_str "fixtures/lifetime-load-kill-origin-v1.sexp"
private meta def creates := include_str "fixtures/lifetime-load-kill-origin-v1.creates"

#eval show IO Unit from do
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "runtime")
  unless runtime.exitCode == 0 && doc.commit == commit do throw (IO.userError "runtime pin")
  let some (f, global, reader, localBinder) := decode doc.file input | throw (IO.userError "origin decode/erase")
  let .ok (start, labels) := initial f | throw (IO.userError "initial state")
  let some (globalAlloc, localAlloc) := decodeCreates creates global reader localBinder |
    throw (IO.userError "translated create origins")
  unless (decodeCreates (creates.replace ") 107 2)" ") 107 1)") global reader localBinder).isNone do
    throw (IO.userError "duplicate translated origin accepted")
  let beforeInstall := run f labels 89 start
  let .value (.object (.pointer (.allocated producedId producedAddr))) := beforeInstall.finalState.control |
    throw (IO.userError "initializer did not return an allocated pointer")
  let some installed := beforeInstall.finalState.stack.findSome? (fun
    | .globalResult name [] _ _ _ => some name
    | _ => none) | throw (IO.userError "missing global installation frame")
  let globalRun := run f labels 90 start
  have _globalTrace := run_sound f labels 90 start
  let .globals [] _ env := globalRun.finalState.control | throw (IO.userError "global installation")
  let some (.object (.pointer (.allocated gid ga))) := env.lookup global | throw (IO.userError "global pointer")
  unless installed.key == global.key && producedId == gid && producedAddr == ga &&
      Initializer.memoryEvents globalRun.actions == ["Create", "Store"] do
    throw (IO.userError "global did not install the returned pointer")
  let mem := globalRun.finalState.memory
  unless (Initializer.checkFootprint mem gid ga 17).isSome do throw (IO.userError "global footprint")
  let some (.procedure _ _ _ [] readerBody) := f.funs.lookup reader | throw (IO.userError "reader lookup")
  -- The library has no main. Enter through the ordinary Raw call rule so the
  -- actual procedure's saved return label is installed from the start.
  let call : State := ⟨.apply (.procedure env) [.loaded (.specified (.pointer (.function reader)))], [], mem⟩
  let .step entered := step f labels call | throw (IO.userError "Raw reader call entry")
  let .effectExpr _ _ := entered.after.control | throw (IO.userError "Raw reader did not enter its body")
  let [.procedureReturn _] := entered.after.stack | throw (IO.userError "Raw reader return frame")
  let localEntry := entered.after
  let some createStep := (List.range 13).find? (fun n =>
    Initializer.memoryEvents (run f labels (n + 1) localEntry).actions == ["Create"]) |
    throw (IO.userError "no local Create step")
  let beforeCreate := run f labels createStep localEntry
  have _prefixToCreate := run_sound f labels createStep localEntry
  let liveMem := beforeCreate.finalState.memory
  let some live := Initializer.checkFootprint liveMem gid ga 17 | throw (IO.userError "pre-Create footprint")
  let beforeBind := run f labels 12 localEntry
  let .value (.object (.pointer (.allocated createdId createdAddr))) := beforeBind.finalState.control |
    throw (IO.userError "missing local Create result")
  let some bound := beforeBind.finalState.stack.findSome? (fun
    | .strongBind (.mk _ (.base (some name, .object .pointer))) _ _ => some name
    | _ => none) | throw (IO.userError "missing local strong-bind frame")
  let localRun := run f labels 13 localEntry
  have _localTrace := run_sound f labels 13 localEntry
  let .effectExpr _ localEnv := localRun.finalState.control | throw (IO.userError "local bind control")
  let some (.object (.pointer (.allocated lid la))) := localEnv.lookup localBinder |
    throw (IO.userError "local pointer")
  unless Initializer.memoryEvents localRun.actions == ["Create"] &&
    bound.key == localBinder.key && createdId == lid && createdAddr == la &&
    lid == liveMem.nextId && (localRun.finalState.memory.allocations.lookup lid).isSome do
    throw (IO.userError "local did not bind its Create result")
  if fresh : liveMem.allocations.lookup lid = none then
    have distinct : gid ≠ lid := by
      intro same
      obtain ⟨_, found, _⟩ := live.down.live.found
      rw [same, fresh] at found
      contradiction
    let origin := fun id => if id = gid then some globalAlloc else if id = lid then some localAlloc else none
    have globalOrigin : origin gid = some globalAlloc := by simp [origin]
    have localOrigin : origin lid = some localAlloc := by simp [origin, Ne.symm distinct]
    if separated : globalAlloc ≠ localAlloc then
      have _injectiveOnOrigins : ∀ i j, (i = gid ∨ i = lid) → (j = gid ∨ j = lid) →
          origin i = origin j → i = j := by
        rintro i j (rfl | rfl) (rfl | rfl) same
        · rfl
        · rw [globalOrigin, localOrigin] at same
          exact (separated (Option.some.inj same)).elim
        · rw [localOrigin, globalOrigin] at same
          exact (separated (Option.some.inj same.symm)).elim
        · rfl
      let some loadBinder := sourceOperands readerBody global localBinder |
        throw (IO.userError "source operand paths or binders")
      let kill := run f labels 75 localRun.finalState
      let some (kp, ks, ke) := operand true kill.finalState |
        throw (IO.userError s!"Kill operand environment: {ending kill.ending}")
      let .ok (.object (.pointer (.allocated ki ka))) := evalUpdate ∅ 2 f kp ke |
        throw (IO.userError "Kill operand evaluation")
      unless ks.key == localBinder.key && ka == la &&
          Initializer.memoryEvents kill.actions == ["Store"] do
        throw (IO.userError "Kill operand is not the local Create result")
      let pre := run f labels 3 kill.finalState
      unless Initializer.memoryEvents pre.actions == [] do throw (IO.userError "pre-Kill trace")
      let .step killed := step f labels pre.finalState | throw (IO.userError "Kill step")
      let .memory "Kill" := killed.action | throw (IO.userError "expected Kill label")
      let some before := Initializer.checkFootprint pre.finalState.memory gid ga 17 |
        throw (IO.userError "global footprint immediately before Kill")
      let some after := Initializer.checkFootprint killed.after.memory gid ga 17 |
        throw (IO.userError "global footprint immediately after Kill")
      have _frame : Mem.Concrete.InitializedInt.Preserved pre.finalState.memory killed.after.memory gid ga :=
        ⟨after.down.live, after.down.bytes.trans before.down.bytes.symm,
          fun i hi => (after.down.plain i hi).trans (before.down.plain i hi).symm⟩
      unless (pre.finalState.memory.allocations.lookup lid).isSome &&
          (killed.after.memory.allocations.lookup lid).isNone do
        throw (IO.userError "Kill did not remove the local allocation")
      let load := run f labels 14 killed.after
      let some (lp, ls, le) := operand false load.finalState |
        throw (IO.userError s!"Load operand environment: {ending load.ending}")
      let .ok (.object (.pointer (.allocated li ia))) := evalUpdate ∅ 2 f lp le |
        throw (IO.userError "Load operand evaluation")
      unless ls.key == loadBinder.key && ia == ga && Initializer.memoryEvents load.actions == [] &&
          (Initializer.checkFootprint load.finalState.memory gid ga 17).isSome do
        throw (IO.userError "Load operand is not the installed global Create result")
      if h : ki = lid ∧ li = gid then
        have _operandOrigins : (origin li, origin ki) = (some globalAlloc, some localAlloc) := by
          rw [h.2, h.1, globalOrigin, localOrigin]
        IO.println s!"Kill ({ki}, {ka}) → {localAlloc}; Load ({li}, {ia}) → {globalAlloc}"
        let (read, result) ← checkReturn f labels load.finalState gid ga
        unless CerberusLifetimeSpineSample.checkSource read do
          throw (IO.userError "Raw source / sampled Common and return certificate")
        IO.println s!"RAW_LIFETIME_RETURN specified_Int {result}"
      else throw (IO.userError "Raw operand origin map")
    else throw (IO.userError "aliased translated allocations")
  else throw (IO.userError "local allocation is not fresh")

end CerberusLifetimeOrigins
