module

import Silmaril.Cerberus.Bmc.CoreDirectData.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreDirectData.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreDirectData

open Silmaril.Cerberus
open Core Bmc.CoreDirectData Bmc.CorePreexec Bmc.Preexec

private abbrev E := TypedExpr Codec.wireModel Unit
private abbrev P := Pexpr Codec.wireModel BaseType Sym
private def rd : Sym := ⟨⟨[]⟩, 1, .none⟩
private def wr : Sym := ⟨⟨[]⟩, 2, .none⟩
private def result : Sym := ⟨⟨[]⟩, 3, .id "binder"⟩
private def use : Sym := ⟨⟨[]⟩, 3, .id "use"⟩
private def units : E := .mk [] (.pure (.mk [] .unit (.val .unit)))
private def inputs : InputKeys := fun k => k == rd.key || k == wr.key
private def t : P := .mk [] .ctype (.val (.ctype (.mk [] (.basic (.integer (.signed .int))))))
private def ptr (s : Sym) : P := .mk [] (.object .pointer) (.sym s)
private def value (s : Sym) : P := .mk [] (.loaded .integer) (.sym s)
private def binder : Pattern Sym := .mk [] (.base (some result, .loaded .integer))
private def load (pol : Core.Polarity) : E := .mk [] (.action (.mk pol (.mk .unknown () (.load t (ptr rd) .na))))
private def store (dst : Sym) (rhs : P) : E :=
  .mk [] (.action (.mk .pos (.mk .unknown () (.store false t (ptr dst) rhs .na))))
private def pair (mode : SeqMode) (pol : Core.Polarity) : E :=
  .mk [] (seqNode mode binder (load pol) (store wr (value use)))
private def branch (a b : E) : E := .mk [] (.if_ (.mk [] .boolean (.val .true)) a b)
private def inactive : E := branch units (pair .strong .pos)

#guard (derive inputs [] (pair .strong .pos)).map Prod.snd == some [(2, 3)]
#guard (derive inputs [] (pair .weak .neg)).map Prod.snd == some [(2, 3)]
#guard (derive inputs [] (branch (pair .weak .pos) (pair .strong .pos))).map Prod.snd ==
  some [(4, 6), (5, 7)]
#guard match sourceWalk (fun k => if inputs k then [] else [99, 100]) [] inactive with
  | some (_, deps) => deps.addr.isEmpty && deps.data == [(5, 7)] && deps.ctrl.isEmpty
  | none => false
#guard match generate inputs (pair .weak .neg) with
  | some out => out.po.isEmpty && out.data.isEmpty
  | none => false
#guard match generate inputs (pair .strong .neg) with
  | some out => out.po == [(2, 3)] && out.data == [(2, 3)]
  | none => false
#guard match generate inputs inactive with
  | some out => out.addr.isEmpty && out.ctrl.isEmpty && out.data == [(5, 7)] &&
    !(guardedB out out.data () 5 7)
  | none => false

-- Missing address evidence, a wrong RHS, a data-dependent address, and a
-- wildcard pattern cannot masquerade as the direct named data link.
#guard (derive (fun _ => false) [] (pair .strong .pos)).isNone
#guard (derive inputs [] (branch units (.mk [] (.sseq binder (load .pos) (store wr (value rd)))))).isNone
#guard (derive inputs [] (.mk [] (.sseq binder (load .pos) (store result (value use))))).isNone
#guard (derive inputs [] (.mk [] (.sseq (.mk [] (.base (none, .loaded .integer))) (load .pos)
  (store wr (value use))))).isNone
#guard (derive inputs [] (.mk [] (.sseq binder (load .pos)
  (.mk [] (.if_ (.mk [] .boolean (.sym use)) units units))))).isNone

end Silmaril.Tests.Cerberus.BmcCoreDirectData
