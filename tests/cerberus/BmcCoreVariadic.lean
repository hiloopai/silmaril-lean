module

import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreVariadic

open Silmaril.Cerberus
open Core Bmc.CoreVariadic Bmc.Preexec

private abbrev EE := E Codec.wireModel Unit
private def fence (pol : Core.Polarity) : EE := .mk [] (.action (.mk pol (.mk .unknown () (.fence .seqCst))))
private def skip : EE := .mk [] (.pure (.mk [] .unit (.val .unit)))
private def par (xs : List EE) : EE := .mk [] (.par xs)
private def discard : Pattern Sym := .mk [] (.base (none, .unit))
private def strong (x y : EE) : EE := .mk [] (.sseq discard x y)
private def weak (x y : EE) : EE := .mk [] (.wseq discard x y)
private def ρ : Bmc.CoreGuard.Bindings Sym Unit := fun _ => none

-- The old action map promotes the left negative event in the first arm,
-- not either of the other negative fences. That new effective polarity
-- escapes the parallel node and is visible to the enclosing weak sequence.
private def body : EE := weak
  (par [strong (fence .neg) (fence .neg), par [skip, fence .pos, fence .neg], skip, fence .pos])
  (fence .pos)

#guard match generate ρ body with
  | none => false
  | some g =>
    let r := g.val
    let pre := r.preexec
    let src := r.plan.sourceInput ⟨[], [], []⟩
    let p := pathId [0, 0, 0]
    let q := pathId [0, 0, 1]
    let n := pathId [0, 1, 1]
    let w := pathId [0, 3]
    let z := pathId [1]
    ids pre == [p, q, n, pathId [0, 1, 2], w, z] &&
      r.rows.map Prod.fst == [[0,0,0], [0,0,1], [0,1,1], [0,1,2], [0,3], [1]] &&
      r.rows.map (·.2.polarity) == [.neg, .neg, .pos, .neg, .pos, .pos] &&
      pre.actions.map (·.polarity) == [.neg, .neg, .pos, .neg, .pos, .pos] &&
      (ids pre).map src.threadOf == [2,2,5,6,8,1] &&
      (r.plan.layout 0 1).parents == [(1,0),(2,0),(3,2),(4,2),(5,2),(6,0),(7,0)] &&
      (r.plan.layout 0 1).next == 8 &&
      src.order == [(p,z),(n,z),(w,z),(p,q)] && pre.po == [(p,q)] && pre.asw == [(p,z),(w,z)]

private def cond (b : Bool) : Pexpr Codec.wireModel BaseType Sym :=
  .mk [] .boolean (.val (if b then .true else .false))
private def inactive : EE := .mk [] (.if_ (cond false) (par [skip, skip, fence .pos]) (fence .pos))
#guard match generate ρ inactive with
  | none => false
  | some g => g.val.rows.map Prod.fst == [[0,2],[1]] &&
    (g.val.plan.layout 0 1).parents == [(1,0),(2,0),(3,0)] &&
    !activeB g.val.preexec () (pathId [0,2]) && activeB g.val.preexec () (pathId [1])

#guard (generate ρ (par [skip])).isNone
#guard (generate ρ (.mk [] (.if_ (cond true) skip (par [skip, skip, .mk [] (.wait 0)])))).isNone

end Silmaril.Tests.Cerberus.BmcCoreVariadic
