module

import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreOccurrenceIds

open Silmaril.Cerberus
open Bmc.CoreOccurrenceIds Bmc.Preexec Bmc.PreexecCat Bmc.Cat

private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def flag : Sym := ⟨⟨[]⟩, 3, .none⟩
private def fence (pol : Core.Polarity) (mo : MemoryOrder) : EE :=
  .mk [] (.action (.mk pol (.mk .unknown () (.fence mo))))
private def repeated : EE := fence .pos .seqCst
private def expr : EE := .mk [] (.sseq (.mk [] (.base (none, .unit)))
  (.mk [] (.if_ (.mk [] .boolean (.sym flag)) (fence .neg .acquire)
    (.mk [] (.bound (fence .pos .release)))))
  (.mk [] (.par [repeated, repeated])))
private def outer : Bmc.CoreGuard.Bindings Sym Bool := fun s =>
  if s.key = flag.key then some id else none
private def deps : DependencyCandidates := ⟨[], [], []⟩

#guard idOf [] == some 1 && idOf [0] == some 2 && idOf [0, 0] == some 4
#guard idOf [0, 1] == some 6 && idOf [1, 0] == some 5 && (idOf [0, 2]).isNone

-- Same leaf syntax at different paths has different IDs. IDs are independent
-- of branch activity; Preexec order is traversal order, not numeric sorting.
#guard match generate outer expr deps with
  | none => false
  | some out =>
    let p := out.preexec
    out.rows.map Prod.fst == [[0, 0], [0, 1, 0], [1, 0], [1, 1]] &&
    ids p == [4, 10, 5, 7] &&
    (vertices (ids p).length).map (fun v => ((out.entry v).signature, (out.entry v).form)) ==
      [((4, .neg), .fence .acquire), ((10, .pos), .fence .release),
        ((5, .pos), .fence .seqCst), ((7, .pos), .fence .seqCst)] &&
    (ids p).filter (activeB p true) == [4, 5, 7] &&
    (ids p).filter (activeB p false) == [10, 5, 7]

-- The check is still a strict source adapter, not an ID allocator for rejected syntax.
#guard (generate outer (.mk [] (.par [repeated])) deps).isNone

end Silmaril.Tests.Cerberus.BmcCoreOccurrenceIds
