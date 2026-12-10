module

meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit TypedBranch TypedBranch.Prefixed
open Chain Chain.Bounded CoreAdapter

private meta def runChecks (p : TypedProfile.FileProjection) (k : Nat) (b : Bool)
    (doc : Codec.Document) (pin : doc.commit = TypedProfile.commit) : IO Unit := do
  let some q := Chain.check p k | throw (IO.userError "chain selection")
  let some a := inspect q.body.spine.reader.source 116 | throw (IO.userError "terminal")
  let lib : Calls.Library p := ⟨doc,⟨[99]⟩,64,pin⟩
  let some ready := Calls.admit lib q a | throw (IO.userError "bounded admission")
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some slot := Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.executeSlot
      p.global doc.file seed ∅ 256 | throw (IO.userError "initializer execution")
  have _entry := Replay.at_entry q a slot ∅ ready.replay
  have _calls := Calls.covered lib q a ready.reader ready.calls b
  let some inputs := Calls.inputs lib q a ready.reader | throw (IO.userError "permissions")
  let root := q.body.spine.readerPath
  let run := root ++ [0,1,0,1]
  let save := root ++ [1]
  let label := a.ctl.runLabel
  let atDepth := fun n => List.replicate n (key (.sym label))
  unless (register q a 3 (atDepth 2)).isSome && (register q a 3 (atDepth 3)).isNone &&
      (register q a 0 []).isNone && (register q a 1 []).isSome &&
      (register q a 3 (List.replicate 3 (key (.sym p.global.name)))).isSome &&
      (Continuation.Inline.reader (fun _ => some 0) true 128 root q.body.spine.reader.source).isNone &&
      (Continuation.Inline.reader Generic.GuardJoin.Occurrence.uid true 0 root q.body.spine.reader.source).isNone &&
      (Continuation.Inline.bindArguments [a.ctl.saved] []).isNone do
    throw (IO.userError "run cutoff, UID alias, label fuel or arity")
  let hidden : Body := .mk [] (.unseq [a.frame.save])
  let bad := {a.frame with no := hidden}
  let wrong := {a.frame with save := ({a.ctl with saveLabel := p.global.name}).save (.loaded .integer)}
  unless (Continuation.Inline.findLabel label 128 hidden).any Option.isNone &&
      (inspect bad.body 116).isNone && (inspect wrong.body 116).isNone &&
      (inspect {a.frame with ret := a.frame.save}.body 116).isNone do
    throw (IO.userError "hidden or mismatched save")
  let some r := ready.reader.find? (fun r => r.call.effect == child run 0 && r.call.occurrence == []) |
    throw (IO.userError "missing substituted converter")
  let c := r.call
  let nested := fun n => {c with stack := List.replicate n (key c.name)}
  let .ok atNine := Calls.one lib (nested 9) | throw (IO.userError "tenth expansion")
  let .error .cutoff := Calls.one lib (nested 10) | throw (IO.userError "eleventh expansion")
  let .error .expansion := Calls.one lib {c with args := []} | throw (IO.userError "bad pure arity")
  let .error .traversalFuel := Calls.descend lib c.effect 0 [] [] c.expr | throw (IO.userError "pure fuel")
  let pair : TypedProfile.Pure := .mk [] .unit (.ctor .tuple [c.expr,c.expr])
  let .ok siblings := Calls.descend lib c.effect 116 (nested 9).stack [] pair |
    throw (IO.userError "sibling calls consumed each other’s depth")
  unless siblings.any (fun x => x.call.occurrence == [0]) && siblings.any (fun x => x.call.occurrence == [1]) do
    throw (IO.userError "missing sibling site")
  let .ok sibling := Calls.one lib (nested 9) | throw (IO.userError "sibling expansion")
  unless atNine.inside.length == 10 && sibling.inside.tail == (nested 9).stack &&
      c.stack == atDepth 1 && Calls.stackAt q a (child save 0) == some [] &&
      ready.initializer.length == 6 && ready.reader.length == 50 &&
      ready.reader.all (fun x => (inputs.pureExpand x.call.effect x.call.occurrence x.call.expr).isSome) &&
      (inputs.pureExpand (child save 0) [] c.expr).isNone do
    throw (IO.userError "scoped registration or restored depth")
  unless Replay.decision q == b do throw (IO.userError "decision")
  for bit in [true,false] do
    let some h := Replay.check q a bit | throw (IO.userError "structural replay")
    have _ := Replay.exact_replay q a bit h.down
    let some out := Replay.produce q a bit | throw (IO.userError "producer")
    let g := Replay.guardId q
    let l := Replay.yesId q
    let r := Replay.noId q
    let t := Replay.resultId q
    unless out.actions.map Prod.snd == List.replicate k true ++ [true,bit,!bit,true] &&
        out.ids == Replay.front q ++ [g,l,r,t] && l != r &&
        out.po == Chain.Producer.prefixPo (Replay.front q) [g,l,r,t] ++ [(r,t),(l,t),(g,t),(g,r),(g,l)] do
      throw (IO.userError "pre-filter mask or order")
    let s := Replay.scope q a bit
    let missing := {s with emitted := fun i => if i+1 == (if bit then r else l) then none else s.emitted i}
    let aliased := {s with uid := fun _ => some 0}
    unless (Continuation.eval missing (walkFuel q 116) [] q.source).isNone &&
        (Continuation.ActionCache.derive aliased (walkFuel q 116) [] q.source).isNone do
      throw (IO.userError "inactive leaf omitted or cache alias")

#eval show IO Unit from do
  let input ← IO.FS.readFile "tests/cerberus/fixtures/global-reader-branch-typed-v1.sexp"
  let some c := TypedBranch.decode input | throw (IO.userError "typed capture")
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "runtime")
  let p := c.projection
  let some (.procedure loc marker rt args suffix) := p.file.funs.lookup p.reader |
    throw (IO.userError "prefixed test: original typed procedure")
  let store (g : Sym) (value : Int) : Body := .mk [] (.bound (.mk [] (.action (.mk .pos (.mk .unknown ()
    (.store false (.mk [] .ctype (.val (.ctype (Mem.Concrete.intType []))))
      (.mk [] (.object .pointer) (.sym g))
      (.mk [] (.loaded .integer) (.val (.loaded (.specified (.integer value))))) .na))))))
  let body (g : Sym) (values : List Int) : Body := values.foldr
    (fun value tail => .mk [] (.sseq (.mk [] (.base (none,.unit))) (store g value) tail)) suffix
  let project (g : Sym) (values : List Int) : {p' : TypedProfile.FileProjection // p'.global = p.global} :=
    let file := {p.file with funs := p.file.funs.insert p.reader (.procedure loc marker rt args (body g values))}
    have same : Bmc.GlobalScalarInit.select file p.converter = Bmc.GlobalScalarInit.select p.file p.converter := by
      unfold Bmc.GlobalScalarInit.select
      rfl
    ⟨⟨p.wire,file,p.converter,p.reader,p.global,same.trans p.selectedGlobal⟩,rfl⟩
  if pin : doc.commit = TypedProfile.commit then
    runChecks p 0 true doc pin
    let long := (project p.global.name [17,19,17,18]).val
    runChecks long 4 false doc pin
    runChecks (project p.global.name [18,17]).val 2 true doc pin
    unless (Chain.check long 3).isNone && (Chain.check (project p.converter [18]).val 1).isNone &&
        (Chain.check (project p.global.name [2147483648]).val 1).isNone do
      throw (IO.userError "prefix fuel, wrong location or out-of-range value")
  else throw (IO.userError "runtime pin")
