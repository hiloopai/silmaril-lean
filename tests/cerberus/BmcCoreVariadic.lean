module

import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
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

private abbrev PE := Pexpr Codec.wireModel BaseType Sym
private def input : Sym := ⟨⟨[]⟩, 10, .none⟩
private def x : Sym := ⟨⟨[]⟩, 11, .id "outer"⟩
private def shadow : Sym := ⟨⟨[]⟩, 11, .id "shadow"⟩
private def ref (s : Sym) : PE := .mk [] .boolean (.sym s)
private def binder (s : Sym) : Pattern Sym := .mk [] (.base (some s, .boolean))
private def bind (s : Sym) (rhs : PE) (e : EE) : EE := .mk [] (.let_ (binder s) rhs e)
private def on (s : Sym) : EE := .mk [] (.if_ (ref s) (fence .pos) (fence .pos))
private def outer : Bmc.CoreGuard.Bindings Sym Bool := fun s =>
  if s.key = input.key then some id else none
private def shadowed : EE := bind shadow (.mk [] .boolean (.not (ref shadow))) (on x)
private def withLet : EE := bind x (ref input) (weak (par [on x, shadowed, on x]) (on x))

-- The inner RHS reads the outer key, despite a different display name. The
-- inner value reverses the guard only in the middle arm, not in the sibling
-- arm or the parent's continuation. Binding adds no event or thread slot.
#guard match generate outer withLet with
  | none => false
  | some g =>
    let r := g.val
    let s := r.plan.sourceInput ⟨[], [], []⟩
    let paths := [[0,0,0,0], [0,0,0,1], [0,0,1,0,0], [0,0,1,0,1], [0,0,2,0], [0,0,2,1], [0,1,0], [0,1,1]]
    let yes := [[0,0,0,0], [0,0,1,0,1], [0,0,2,0], [0,1,0]]
    let no := [[0,0,0,1], [0,0,1,0,0], [0,0,2,1], [0,1,1]]
    let left := (paths.take 6).map pathId
    let right := (paths.drop 6).map pathId
    r.rows.map Prod.fst == paths && ids r.preexec == paths.map pathId &&
      (ids r.preexec).map s.threadOf == [2,2,3,3,4,4,1,1] &&
      (r.plan.layout 0 1).parents == [(1,0),(2,0),(3,0)] &&
      r.preexec.po.isEmpty && r.preexec.asw == left.flatMap (fun a => right.map (a, ·)) &&
      (ids r.preexec).filter (activeB r.preexec true) == yes.map pathId &&
      (ids r.preexec).filter (activeB r.preexec false) == no.map pathId

private def binaryLet : EE := bind x (ref input) (par [shadowed, on x])
example (g : Generated Bool) (h : generate outer binaryLet = some g) :
    ∃ t, Bmc.ScopedBody.Scoped outer binaryLet t := by
  apply (generate_exact outer binaryLet g h).1.toScoped
  simp [binaryLet, shadowed, bind, par, on, fence, BinaryPar]

private def wrongType : PE := .mk [] (.loaded .integer) (.sym input)
private def nestedRhs : PE := .mk [] .boolean (.let_ (binder x) (cond true) (ref x))
#guard (generate outer (bind x wrongType skip)).isNone
#guard (generate outer (bind x nestedRhs skip)).isNone
#guard (generate outer (bind x (ref x) skip)).isNone
#guard (generate outer (par [bind x (cond true) skip, skip, on x])).isNone
#guard (generate outer (.mk [] (.if_ (cond true) skip (bind x wrongType skip)))).isNone
#guard (generate outer (.mk [] (.wseq (binder x) (fence .pos) (on x)))).isNone

private def rd : Sym := ⟨⟨[]⟩, 20, .none⟩
private def wr : Sym := ⟨⟨[]⟩, 21, .none⟩
private def loaded : Sym := ⟨⟨[]⟩, 22, .none⟩
private def later : Sym := ⟨⟨[]⟩, 23, .none⟩
private def inactiveBinder : Sym := ⟨⟨[]⟩, 24, .none⟩
private def keys : Bmc.CoreDirectData.InputKeys := fun k => k == rd.key || k == wr.key
private def cty : PE := .mk [] .ctype (.val (.ctype (.mk [] (.basic (.integer (.signed .int))))))
private def ptr (s : Sym) : PE := .mk [] (.object .pointer) (.sym s)
private def load (pol : Core.Polarity) : EE := .mk [] (.action (.mk pol (.mk .unknown () (.load cty (ptr rd) .na))))
private def store (dest value : Sym) : EE := .mk [] (.action (.mk .pos (.mk .unknown ()
  (.store false cty (ptr dest) (.mk [] (.loaded .integer) (.sym value)) .na))))
private def named (mode : Bmc.CorePreexec.SeqMode) (s : Sym) (l r : EE) : EE :=
  .mk [] (Bmc.CoreDirectData.seqNode mode (.mk [] (.base (some s, .loaded .integer))) l r)
private def motif (mode : Bmc.CorePreexec.SeqMode) (s : Sym) : EE := named mode s (load .neg) (store wr s)
private def wideData : EE := weak (par [motif .strong loaded, fence .pos, motif .weak later,
  .mk [] (.if_ (cond true) skip (motif .strong inactiveBinder))]) (fence .pos)

-- The walk retains raw inactive and weak-negative candidates. Only ordinary
-- po filters the latter; neither parallel siblings nor the continuation
-- acquire data edges from the first arm's load.
#guard match generateDirect (σ := Unit) keys wideData with
  | none => false
  | some g =>
    let a := (pathId [0,0,0], pathId [0,0,1])
    let b := (pathId [0,2,0], pathId [0,2,1])
    let c := (pathId [0,3,1,0], pathId [0,3,1,1])
    let ids' := [a.1, a.2, pathId [0,1], b.1, b.2, c.1, c.2, pathId [1]]
    let r := g.val
    let s := r.body.plan.sourceInput (Bmc.CoreDirectData.candidates r.data)
    r.data == [a,b,c] && r.preexec.data == [a,c] && r.preexec.po == [a,c] &&
      r.preexec.addr.isEmpty && r.preexec.ctrl.isEmpty && ids r.preexec == ids' &&
      ids'.map s.threadOf == [2,2,3,4,4,5,5,1] &&
      r.preexec.asw.contains (a.1, pathId [1]) &&
      guardedB r.preexec r.preexec.data () a.1 a.2 && !guardedB r.preexec r.preexec.data () c.1 c.2

-- Arbitrary incoming taint at unmarked keys does not affect the ordered
-- candidates; even the inactive arm's binder is written by the source walk.
private def seeded : Bmc.CoreDirectData.Taints := fun k => if keys k then [] else [999]

#guard match (certifyClosed keys [] wideData).map Subtype.val, walkDirect seeded [] wideData with
  | some expected, some (last, actual) => expected == actual &&
      last rd.key == [] && last wr.key == [] && last input.key == [999] &&
      last loaded.key == [pathId [0,0,0]] && last later.key == [pathId [0,2,0]] &&
      last inactiveBinder.key == [pathId [0,3,1,0]]
  | _, _ => false

example (g : DirectGenerated Unit) (h : generateDirect keys wideData = some g) :
    ∃ last, walkDirect seeded [] wideData = some (last, g.val.data) ∧ Bmc.CoreDirectData.Clean keys last :=
  (generate_direct_closed keys wideData g h).2.walk_exact seeded (by intro k hk; simp [seeded, hk])

open Bmc.PreexecCat in
-- The second load is weak-negative, so its motif survives as a copy but
-- not as a data edge. This check is independent of the load's chosen RF
-- source: here that source is the store in the first arm (at offset zero
-- in the separately supplied RF facts).
#guard match h : generateDirect (σ := Unit) keys wideData with
  | none => false
  | some g =>
    let m := g.metadata h
    let copies := g.copyTable h
    match copies.pairs with
    | [(readA, writeA), (readB, writeB), (_, writeInactive)] =>
      let active := fun i => activeB m.preexec () (actionId m.preexec i)
      let values : ScalarValues (ids m.preexec).length :=
        ⟨fun i => if i == readA || i == readB then some 7 else none,
          fun i => if i == writeA || i == writeB then some 7 else none⟩
      let mismatch := { values with storePayload := fun i => if i == writeB then some 8 else values.storePayload i }
      let missing := { values with readResult := fun i => if i == readB then none else values.readResult i }
      let witness : Bmc.BaseWitness.Witness (ids m.preexec).length :=
        ⟨fun i => (m.entry i).form.kind, fun r s => r == readB && s == writeA,
          fun _ => writeA, fun _ => 1,
          ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none,
            fun r s => values.readResult r == values.storePayload s⟩⟩
      active readB && active writeB && !active writeInactive &&
        !(m.preexec.data.contains (actionId m.preexec readB, actionId m.preexec writeB)) &&
        copies.check () values && !(copies.check () mismatch) && !(copies.check () missing) &&
        witness.rfInv readB != writeB && witness.checkRead active readB
    | _ => false

private def rejects (e : EE) : Bool := (generateDirect (σ := Unit) keys e).isNone
#guard rejects (par [motif .strong loaded, store wr loaded, skip])
#guard rejects (par [motif .strong loaded, named .weak later (load .pos) (store wr loaded), skip])
#guard rejects (named .strong loaded (load .pos) (store loaded loaded))
#guard rejects (named .strong loaded (load .pos) (weak (store wr loaded) (store wr loaded)))
#guard rejects (weak (motif .strong loaded) (on loaded))
#guard rejects (.mk [] (.if_ (cond true) skip (named .weak loaded (load .pos) (store wr later))))
#guard (generateDirect (σ := Unit) (fun _ => false) wideData).isNone
#guard (generate (σ := Unit) (fun _ => none) wideData).isNone

end Silmaril.Tests.Cerberus.BmcCoreVariadic
