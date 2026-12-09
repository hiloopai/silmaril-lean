module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs

/-! The post-SSA cut is specific to the lifetime probe. Neither the singleton
profile nor the ordinary action adapter admits Kill as a result of this test. -/

namespace CerberusLifetimeTyped
open Silmaril Silmaril.TaggedCodec Silmaril.Cerberus Core Core.Dynamics
open Bmc.GlobalScalarInit (Body)
open Codec (nat str option)
open Bmc.GlobalScalarInit.TypedProfile
open Bmc.GlobalScalarInit.BodyRead

public def project : Nat → Wire → Option Wire
  | 0, _ => none
  | fuel + 1, w@(.tag tag _ cs) =>
    if tag.startsWith "$typed_loc_" then Codec.encodeLoc <$> wireLocation w
    else if !(allowedTags.contains tag || ["Abmc", "Abmc_id", "Kill"].contains tag) ||
        (tag == "Symbol" && !supportedSymbol w) then none
    else node tag <$> (List.ofFn cs).mapM (project fuel)
  | _ + 1, w@(.atom _) => some w

public def body : Nat → Wire → Option Body
  | 0, _ => none
  | fuel + 1, w => do
    let [a, n] ← fields "Expr" w | none
    let .tag tag _ cs := n | none
    match tag, List.ofFn cs with
    | "Esseq", [pat, l, r] =>
      return .mk (← annotations.dec a) (.sseq (← Codec.pattern.dec pat) (← body fuel l) (← body fuel r))
    | "Ebound", [inner] => return .mk (← annotations.dec a) (.bound (← body fuel inner))
    | "Eaction", [p] =>
      if let some [pol, a'] := fields "Paction" p then
        if let some [loc, u, op] := fields "Action" a' then
          if let some [ct, ptr] := fields "Kill" op then
            let _ ← Codec.unit.dec u
            return .mk (← annotations.dec a) (.action (.mk (← Codec.polarity.dec pol)
              (.mk (← Codec.loc.dec loc) () (.kill (.static (← Codec.ctype.dec ct)) (← pureExpr fuel ptr)))))
      expr (fuel + 1) w
    | _, _ => expr (fuel + 1) w

structure Capture where
  global : Sym
  loc : Loc
  marker : Option Nat
  root : Body

def decode (text : String) : Option Capture := do
  let wire ← Formats.SExpEncoding.parseTagged? text
  let [version, pin, globals, fn, decl] ← fields "$bmc_lifetime_typed" wire | none
  if (← nat.dec version) != 1 || (← str.dec pin) != "b3e11ea334e95359907d4abf9194f0e7fedc6c6a" then none else
  let [g] ← fields "$list" globals | none
  let global ← Codec.sym.dec (← project 64 g)
  let fn ← Codec.sym.dec (← project 64 fn)
  let [l, m, t, ps, e] ← fields "Proc" (← project 64 decl) | none
  let [] ← fields "$list" ps | none
  let .loaded .integer ← Codec.baseType.dec t | none
  if global.description != .objectAddress "g" || fn.description != .id "read_g" then none else
  return ⟨global, ← Codec.loc.dec l, ← (option nat).dec m, ← body 64 e⟩

def atPath : List Nat → Body → Option Body
  | [], e => some e
  | 0 :: ps, .mk _ (.sseq _ l _) | 0 :: ps, .mk _ (.wseq _ l _) => atPath ps l
  | 1 :: ps, .mk _ (.sseq _ _ r) | 1 :: ps, .mk _ (.wseq _ _ r) => atPath ps r
  | 0 :: ps, .mk _ (.bound e) => atPath ps e
  | _, _ => none

def hasUid (n : Nat) : Body → Bool
  | .mk anns _ => anns.filterMap (fun | .bmc (.id i) => some i | _ => none) == [n]

def innerPath : List Nat := [0, 1, 0, 0, 0]
def killPath : List Nat := [0, 0, 1, 1, 0]

structure Cut (c : Capture) where
  localAnn : List Annot
  localBinder : Sym
  killAnn : List Annot
  killPointer : Sym
  reader : Load
  inner : Body
  innerAt : atPath innerPath c.root = some inner
  innerExact : inner = reader.body
  killKey : killPointer.key = localBinder.key
  loadKey : reader.pointer.key = reader.binder.key

def checkPrefix (c : Capture) (kill : Body) : Option (List Annot × Sym × List Annot × Sym) := do
  let .mk _ (.sseq (.mk _ (.base (none, .unit)))
      (.mk _ (.sseq (.mk _ (.base (none, .unit))) scope _)) _) := c.root | none
  let .mk _ (.sseq (.mk pa (.base (some localBinder, .object .pointer))) create
      (.mk _ (.sseq (.mk _ (.base (none, .unit))) init cleanup))) := scope | none
  let .mk _ (.sseq (.mk _ (.base (some literal, .loaded .integer)))
    (.mk _ (.bound (.mk _ (.pure _)))) store) := init | none
  let .mk _ (.sseq (.mk _ (.base (none, .unit))) _ (.mk _ (.pure (.mk _ .unit (.val .unit))))) := cleanup | none
  let .mk _ (.action (.mk .pos (.mk _ () (.create align ct _)))) := create | none
  let .mk _ (.object .integer) (.ctor .ivAlignof [alignTy]) := align | none
  let .mk _ (.action (.mk .pos (.mk _ () (.store false storeTy (.mk _ (.object .pointer) (.sym sp)) _ .na)))) := store | none
  for ty in [ct, alignTy, storeTy] do
    let .mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))) := ty | none
    pure ()
  let .mk _ (.action (.mk .pos (.mk _ () (.kill (.static (.mk _ (.basic (.integer (.signed .int)))))
    (.mk ka (.object .pointer) (.sym kp)))))) := kill | none
  if !(hasUid 106 scope && hasUid 107 create && hasUid 116 store &&
    hasUid 209 kill && localBinder.key == sp.key && localBinder.key == kp.key &&
    localBinder.key != c.global.key && localBinder.key != literal.key) then none else
  return (pa, localBinder, ka, kp)

def check (c : Capture) (kp ip : List Nat) : Option (Cut c) := do
  if kp != killPath || ip != innerPath then none else
  let kill ← atPath kp c.root
  let (pa, localBinder, ka, killPointer) ← checkPrefix c kill
  let .mk _ (.sseq (.mk _ (.base (some _, .loaded .integer)))
      (.mk _ (.bound _)) (.mk _ (.run () _ _))) ← atPath [0, 1, 0] c.root | none
  match hi : atPath innerPath c.root with
  | none => none
  | some inner =>
    match h : loadBody c.loc c.marker inner with
    | none => none
    | some reader =>
      let rhs ← atPath (innerPath ++ [0]) c.root
      let read ← atPath (innerPath ++ [1]) c.root
      if hasUid 216 inner && hasUid 217 rhs && hasUid 219 read && reader.globalRef.key == c.global.key &&
          reader.binder.key != reader.globalRef.key then
        if keys : killPointer.key = localBinder.key ∧ reader.pointer.key = reader.binder.key then
          some ⟨pa, localBinder, ka, killPointer, reader, inner, hi,
            ((loadBody_iff ..).mp h).2.2, keys.1, keys.2⟩
        else none
      else none

/-- The reader reconstructed by `loadBody_iff` is a subtree of the decoded
post-SSA procedure, not a new procedure inserted into a projected file. -/
theorem Cut.readerAt {c : Capture} (cut : Cut c) :
    atPath innerPath c.root = some cut.reader.body := cut.innerAt.trans (congrArg some cut.innerExact)

private theorem evalSym (program : Program) (fuel : Nat) (ann : List Annot)
    {env : Env} {s : Sym} {v : Val} (h : env.lookup s = some v) :
    evalUpdate ∅ (fuel + 1) program (.mk ann () (.sym s)) env = .ok v := by
  simp [evalUpdate, h, pure, Except.pure]

private theorem fromBind (env : Env) (s b : Sym) (v : Val) (h : s.key = b.key) :
    (extendEnv [(b, v)] env).lookup s = some v :=
  (congrArg (fun key => Finmap.lookup key (env.insert b v)) h).trans (Map.lookup_insert ..)

/-- Conditional lexical evaluation only. `localPtr` is the pointer returned by
create, if it succeeds; `globalPtr` is whatever the reader environment binds.
No allocation, load result, or memory-frame theorem is assumed by the checker. -/
theorem Cut.operands {c : Capture} (cut : Cut c) (program : Program) (fuel : Nat) (beforeCreate readerEnv : Env)
    (localPtr globalPtr : Mem.Concrete.Pointer)
    (globalBound : readerEnv.lookup cut.reader.globalRef = some (.object (.pointer globalPtr))) :
    let lv : Val := .object (.pointer localPtr)
    let gv : Val := .object (.pointer globalPtr)
    matchPattern (.mk cut.localAnn (.base (some cut.localBinder, .object .pointer))) lv =
        some [(cut.localBinder, lv)] ∧
      evalUpdate ∅ (fuel + 1) program (.mk cut.killAnn () (.sym cut.killPointer))
        (extendEnv [(cut.localBinder, lv)] beforeCreate) = .ok lv ∧
      evalUpdate ∅ (fuel + 1) program (.mk cut.reader.globalAnn () (.sym cut.reader.globalRef))
        readerEnv = .ok gv ∧
      matchPattern cut.reader.pattern gv = some [(cut.reader.binder, gv)] ∧
      evalUpdate ∅ (fuel + 1) program (.mk cut.reader.pointerAnn () (.sym cut.reader.pointer))
        (extendEnv [(cut.reader.binder, gv)] readerEnv) = .ok gv :=
  ⟨rfl, evalSym _ _ _ (fromBind _ _ _ _ cut.killKey), evalSym _ _ _ globalBound, rfl,
    evalSym _ _ _ (fromBind _ _ _ _ cut.loadKey)⟩

private def wire := include_str "fixtures/lifetime-load-kill-typed-v1.sexp"
def captured := decode wire

#guard (Bmc.GlobalScalarInit.TypedProfile.decode (include_str "fixtures/global-reader-typed-v1.sexp")).isSome
#guard (Bmc.GlobalScalarInit.TypedProfile.decode wire).isNone
#guard (captured.map fun c => (check c killPath innerPath).isSome) == some true
#guard (captured.map fun c => (check c [0, 0, 1, 0, 1] innerPath).isNone) == some true
#guard (captured.map fun c => (check c killPath (innerPath ++ [1])).isNone) == some true

-- Keep the real annotation, type, and shape; replace only the Kill symbol key.
#guard (do
  let c ← captured
  let .mk ann (.action (.mk pol (.mk loc () (.kill kind (.mk pa ty (.sym _)))))) ←
    atPath killPath c.root | none
  let wrong : Body := .mk ann (.action (.mk pol (.mk loc () (.kill kind (.mk pa ty (.sym c.global))))))
  return (checkPrefix c wrong).isNone) == some true

private def spineRow (tag : String) (line : String) : Option (List Nat) := do
  let "LIFETIME_SPINE" :: t :: ns := line.splitOn " " | none
  if t != tag then none else ns.mapM String.toNat?

/-- Actual reference classes from a single native checkpoint. Only the
selected pair is reindexed: Load-first locally, sorted by AID on the wire. -/
private def spineChecks : Option Bool := do
  let c ← captured
  let path := [0,1,0]
  let .mk _ (.sseq _ _ (.mk _ (.run () _
      [.mk _ _ (.call (.sym conv) [_, .mk _ _ (.sym retainedArg)])]))) ←
    Bmc.GlobalScalarInit.TypedBranch.Skeleton.atPath path c.root | none
  let wire ← Formats.SExpEncoding.parseTagged? (include_str "fixtures/lifetime-load-kill-inline-v1.sexp")
  let [v, pin, run, inl] ← fields "$bmc_reader_inline" wire | none
  if (← nat.dec v) != 1 || (← str.dec pin) != commit then none else
  let run ← nat.dec run
  let inl ← body 64 (← project 64 inl)
  let inlined := fun id => if id == run then some inl else none
  let s ← ResultSpine.select c.root path c.loc c.marker conv inlined
  let text := include_str "fixtures/lifetime-load-kill-spine-maps-v1.trace"
  let ["LIFETIME_SPINE v1", events, common, forward, bind, inlineRow, control, ""] := text.splitOn "\n" | none
  let [lu, la, le, ku, ka, ke, emitted] ← spineRow "events" events | none
  let [cs, ci, cr, ca, payload] ← spineRow "common" common | none
  let [x, wu, w, bu, b] ← spineRow "forward" forward | none
  let [bs, bi, br, ba, sym, lhs, rhs] ← spineRow "bind" bind | none
  let [ru, iu, au, ar] ← spineRow "inline" inlineRow | none
  let ["LIFETIME_SPINE", "control", wr, "same-value-true-rejected"] := control.splitOn " " | none
  let wr ← wr.toNat?
  let .mk killAnn _ ← Bmc.GlobalScalarInit.TypedBranch.Skeleton.atPath [0,0,1,1,0] c.root
  if ResultSpine.uid killAnn != some ku || lu == ku || le == ke || ka >= la || br == wr ||
      ru != s.runId || iu != s.inlineId then none else pure ()
  let maps : ResultSpine.Maps Nat 2 :=
    ⟨fun i => if i == 0 then some s.loadId else some ku,
     fun i => if i == 1 then some (lu, emitted) else none,
     inlined,
     fun uid => ([(lu,x),(wu,w),(bu,b)] : List (Nat × Nat)).lookup uid,
     fun uid => if uid == au then some ar else none,
     fun key => if key == s.receiver.key then some sym else none,
     [(lhs,rhs)]⟩
  let roots : ResultSpine.Roots Nat := ⟨⟨cs,ci,cr,ca⟩,⟨bs,bi,br,ba⟩,payload,lhs,rhs⟩
  let order := Equiv.swap (0 : Fin 2) 1
  let linked ← ResultSpine.check maps c.root path c.loc c.marker conv order 0
  let _ ← ResultSpine.attach linked.linked roots
  -- Give the wrong Event the very same scalar; occurrence identity still fails.
  let wrongRows := { maps with read := fun i => if i == 0 then some (ku,payload) else maps.read i }
  let wrongEvent := ResultSpine.check wrongRows c.root path c.loc c.marker conv (Equiv.refl _) 0
  let wrongBind := ResultSpine.attach linked.linked { roots with bindingRhs := sym }
  let wrongRoot := ResultSpine.attach linked.linked { roots with binding := { roots.binding with asserted := wr } }
  -- Preserve all equation references and annotations, but undo the SSA
  -- substitution at the real inline argument. The retained key must fail.
  let .mk ia (.pure (.mk ca ty (.call callee [ct, .mk aa aty (.sym _)]))) := inl | none
  let wrongInline : Body := .mk ia (.pure (.mk ca ty (.call callee [ct, .mk aa aty (.sym retainedArg)])))
  let wrongMaps := { maps with inlineBody := fun id => if id == run then some wrongInline else none }
  return retainedArg.key != s.receiver.key && s.loadId == 219 && s.weakId == 216 && s.boundId == 215 &&
    s.runId == 222 && s.inlineId == 223 && s.argumentId == 226 &&
    wrongEvent.isNone && wrongBind.isNone && wrongRoot.isNone &&
    (ResultSpine.check wrongMaps c.root path c.loc c.marker conv order 0).isNone

#guard spineChecks == some true

end CerberusLifetimeTyped
