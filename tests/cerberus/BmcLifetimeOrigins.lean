module

meta import tests.cerberus.BmcLifetimeTyped
meta import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Core.Run.Thms

/-! Execute the actual lifetime probe's typed-source prefix in Raw, stopping
at the local Create result before the local Store, Kill, Load or return. -/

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
  let localEntry : State := ⟨.effectExpr readerBody env, [], mem⟩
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
      IO.println s!"global ({gid}, {ga}) → {globalAlloc}; local ({lid}, {la}) → {localAlloc}"
    else throw (IO.userError "aliased translated allocations")
  else throw (IO.userError "local allocation is not fresh")

end CerberusLifetimeOrigins
