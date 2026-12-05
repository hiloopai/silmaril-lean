module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

namespace Silmaril.Tests.Cerberus.BmcGlobalScalarInit

open Silmaril.Cerberus Core Bmc Bmc.GlobalScalarInit Bmc.Preexec Bmc.PreexecCat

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

end Silmaril.Tests.Cerberus.BmcGlobalScalarInit
