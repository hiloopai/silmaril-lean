module

import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreActionMetadata

open Silmaril.Cerberus
open Bmc.CoreActionMetadata Bmc.Preexec Bmc.PreexecCat Bmc.Cat Bmc.ConcreteRC11

private abbrev PE := Core.Pexpr Codec.wireModel Core.BaseType Sym
private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private abbrev PA := Core.PolarizedAction Codec.wireModel Unit Core.BaseType Sym
private def flag : Sym := ⟨⟨[]⟩, 1, .none⟩
private def address : Sym := ⟨⟨[]⟩, 2, .none⟩
private def intType : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def ty : PE := .mk [] .ctype (.val (.ctype intType))
private def ptr : PE := .mk [] (.object .pointer) (.sym address)
private def value : PE := .mk [] (.loaded .integer) (.val (.loaded (.specified (.integer 7))))
private def load : PA := .mk .neg (.mk .unknown () (.load ty ptr .acquire))
private def store : PA := .mk .pos (.mk .unknown () (.store false ty ptr value .release))
private def fence : PA := .mk .pos (.mk .unknown () (.fence .seqCst))
private def action (a : PA) : EE := .mk [] (.action a)
private def expr : EE := .mk [] (.sseq (.mk [] (.base (none, .unit)))
  (.mk [] (.if_ (.mk [] .boolean (.sym flag)) (action load) (action store))) (action fence))
private def outer : Bmc.CoreGuard.Bindings Sym Bool := fun s =>
  if s.key = flag.key then some id else none
private def idOf : Ids
  | [0, 0] => some 30
  | [0, 1] => some 10
  | [1] => some 20
  | _ => none
private def deps : DependencyCandidates := ⟨[], [], []⟩

#guard match generate outer idOf expr deps with
  | none => false
  | some g =>
    let p := g.preexec
    let vs := vertices (ids p).length
    let c := g.candidate (fun _ => .ordinary 19) (fun a b => a.val == 0 && b.val == 1) id
      (fun a => Int.ofNat a.val + 1)
      ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => some true,
        fun a b => a.val == 0 && b.val == 1⟩
    ids p == [30, 10, 20] &&
    vs.map (fun v => (g.entry v).signature) == [(30, .neg), (10, .pos), (20, .pos)] &&
    vs.map (fun v => (c.event v).form) == [.load .acquire, .store .release, .fence .seqCst] &&
    (vs.filter fun v => (c.event v).inSet .r).map (actionId p) == [30] &&
    (vs.filter fun v => (c.event v).inSet .w).map (actionId p) == [10] &&
    (vs.filter fun v => (c.event v).inSet .f).map (actionId p) == [20] &&
    vs.any (fun a => vs.any fun b => c.sameLoc a b && c.value.readEqIndexed a b) &&
    (ids p).filter (activeB p true) == [30, 20] &&
    (ids p).filter (activeB p false) == [10, 20]

#guard (generate outer (fun _ => some 0) expr deps).isNone
#guard (generate outer (fun _ => none) expr deps).isNone
#guard (classify 1 (.mk .pos (.mk .unknown () (.load ty ty .relaxed)) : PA)).isNone
#guard (classify 1 (.mk .pos (.mk .unknown () (.store false ptr ptr value .release)))).isNone
#guard (classify 1 (.mk .pos (.mk .unknown () (.linuxFence .mb)) : PA)).isNone
-- Static classification preserves C tags; it does not claim C-mode legality.
#guard (classify 1 (.mk .pos (.mk .unknown () (.load ty ptr .consume)))).map Entry.form == some (.load .consume)

end Silmaril.Tests.Cerberus.BmcCoreActionMetadata
