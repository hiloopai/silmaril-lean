module

import Silmaril.Cerberus.Bmc.CoreDirectFork.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreDirectFork.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreDirectFork

open Silmaril.Cerberus
open Core Bmc.CoreDirectFork Bmc.Preexec

private abbrev EE := E Codec.wireModel Unit
private def fence (pol : Core.Polarity := .pos) : EE := .mk [] (.action (.mk pol (.mk .unknown () (.fence .seqCst))))
private def skip : EE := .mk [] (.pure (.mk [] .unit (.val .unit)))
private def children (xs : List EE) : EE := .mk [] (.par xs)
private def discard (ty : BaseType := .unit) : Pattern Sym := .mk [] (.base (none, ty))
private def strong (x y : EE) : EE := .mk [] (.sseq (discard .unit) x y)
private def weak (x y : EE) : EE := .mk [] (.wseq (discard .unit) x y)
private def ρ : Bmc.CoreGuard.Bindings Sym Unit := fun _ => none
private def nested : EE := strong (fence .pos) (children [fence .pos, fence .pos])
private def linear : EE := weak (fence .pos) (fence .pos)
private def group : EE := children [nested, linear, fence .pos]

#guard match generate ρ (strong (fence .pos) group) with
  | none => false
  | some g =>
    let r := g.val
    let s := r.sourceInput
    let p := s.build
    ids p == [4, 9, 21, 29, 10, 14, 7] && p.initialActions.isEmpty &&
      r.rows.map (fun (path, e) => (path, e.id)) ==
        [([0], 4), ([1, 0, 0], 9), ([1, 0, 1, 0], 21), ([1, 0, 1, 1], 29),
         ([1, 1, 0], 10), ([1, 1, 1], 14), ([1, 2], 7)] &&
      (ids p).map s.threadOf == [1, 2, 3, 4, 5, 5, 6] &&
      r.layout.parents == [(1, 0), (2, 1), (3, 1), (4, 0), (5, 0)] && r.layout.next == 6 &&
      s.order == [(4, 9), (4, 21), (4, 29), (4, 10), (4, 14), (4, 7), (9, 21), (9, 29), (10, 14)] &&
      p.po == [(10, 14)] && p.asw == [(4, 9), (4, 10), (4, 14), (4, 7), (9, 21), (9, 29)]

-- Weak sequencing drops the outer product from a negative prefix; strong
-- sequencing uses it but does not overwrite the recorded syntax polarity.
#guard match generate ρ (weak (fence .neg) group), generate ρ (strong (fence .neg) group) with
  | some w, some s =>
    w.val.sourceInput.build.asw == [(9, 21), (9, 29)] &&
    s.val.sourceInput.build.asw.contains (4, 9) && s.val.leader.polarity == .neg
  | _, _ => false

-- The translated statement wrapper adds no action or order; even an empty
-- child still consumes its own TID, and the reported paths retain the wrapper.
private def wrapped : EE := .mk [] (.wseq (discard (.tuple [.unit, .unit, .unit]))
  (children [fence .pos, skip, fence .pos]) skip)
#guard match generate ρ (strong (fence .pos) wrapped) with
  | none => false
  | some g =>
    let r := g.val
    let s := r.sourceInput
    r.rows.map Prod.fst == [[0], [1, 0, 0], [1, 0, 2]] && r.layout.parents == [(1, 0), (2, 0), (3, 0)] &&
    ids s.build == [4, 5, 7] && (ids s.build).map s.threadOf == [1, 2, 4] &&
    s.build.po.isEmpty && s.build.asw == [(4, 5), (4, 7)]

private def bad : EE := .mk [] (.if_ (.mk [] .boolean (.val .true)) (fence .pos) (.mk [] (.wait 0)))
#guard (generate ρ (strong (fence .pos) (children [bad, skip, skip]))).isNone
#guard (generate ρ (strong (fence .pos) (children [skip, skip, skip, skip]))).isNone

end Silmaril.Tests.Cerberus.BmcCoreDirectFork
