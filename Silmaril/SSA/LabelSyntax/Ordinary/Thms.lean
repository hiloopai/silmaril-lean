module

public import Silmaril.SSA.LabelSyntax.Ordinary.Defs
import Silmaril.Proofs.SSA.LabelSyntax.Ordinary

/-! New checks of ordinary SSA quotations through Neel Krishnaswami's translations. -/

open SSA
open scoped Silmaril.SSA.LabelSyntax

namespace Silmaril.SSA.LabelSyntax.Ordinary

variable {S : Sig} {Γ K : Ctx S} {A B : S.Ty}

/-- The flat telescope is oldest first. The lexical body sees the newest binder first. -/
public theorem rgn_swap :
    (ssaBlock% [p] [out] { let (x, y) := p; br out((y, x)) } :
      Ord.Blk S (.prod A B :: Γ) [A, B] (.prod B A :: K)).rgn =
      lexSSA% [p] [out] { let (x, y) := p; br out((y, x)) } := rfl

/-- The conversion inserts effect subsumption for the instruction argument. -/
public theorem rgn_instruction (f : S.EOp) :
    (ssaBlock% [v] [out] { let x := eop(f, v); br out(x) } :
      Ord.Blk S (S.esrc f :: Γ) [S.etrg f] (S.etrg f :: K)).rgn =
      lexSSA% [v] [out] { let x ← eop(f, up(v)); br out(x) } := rfl

/-- Regionizing a well-formed program recovers the two sibling blocks and the value
captured from the entry block, modulo the empty where-blocks of strict regions. -/
public theorem recover_pair :
    let p : Ord.WfProg S (.prod A B :: Γ) (.prod A B :: K) :=
      wfSSA% [pairArg] [out] {
        let (x, y) := pairArg;
        where { br first(x) } [
          first(a : A) => br second((a, y)),
          second(b : .prod A B) => br out(b)
        ]
      }
    Rgn.Eqv (p.der.reg p.prog)
      (lexSSA% [pairArg] [out] {
        let (x, y) := pairArg;
        where { br first(x) } [
          first(a : A) => br second((a, y)),
          second(b : .prod A B) => br out(b)
        ]
      }) := Silmaril.Proofs.SSA.LabelSyntax.recover_pair

example : (ssaVal% [v] { inr(((), v)) } : Ord.Val S [A] (.sum B (.prod .unit A))).tm =
    iter% [v] { inr(((), v)) } := rfl

example : (ssaTerm% [s] [yes, no] { case s of | x => br yes(x) | y => br no(y) } :
    Ord.Tmr S [.sum A B] [A, B]).rgn =
    lexSSA% [s] [yes, no] { case s of | x => br yes(x) | y => br no(y) } := rfl

example (p : S.POp) : Ord.Blk S [S.psrc p] [S.ptrg p, S.ptrg p] [S.ptrg p] :=
  ssaBlock% [arg] [out] { let x := pop(p, arg); let y := x; br out(y) }

example : Ord.SRgn S [.zero] [] := strictSSA% [v] [] { abort(v) }

example : Ord.ARgn S [.sum A .zero] [A] :=
  anfSSA% [v] [out] {
    where { case v of | a => br ok(a) | b => let x := abort(b); br ok(x) } [
      ok(x : A) => br out(x)
    ]
  }

local elab "blockReturn%" x:ident : term <= ty => do
  elaborate .block #[x] #[x] (← `(labelExpr| br $x($x:ident))) ty

example : (blockReturn% x : Ord.Blk S [A] [] [A]) = .end_ (.br .z (.var .z)) := rfl

/-- error: expected an ordinary SSA value -/
#guard_msgs in
example (p : S.POp) : Ord.Tmr S [S.psrc p] [S.ptrg p] := ssaTerm% [a] [out] { br out(pop(p, a)) }

/-- error: expected an ordinary SSA terminator -/
#guard_msgs in
example : Ord.SRgn S [.sum A A] [A] :=
  strictSSA% [s] [k] { case s of | a => br k(a) | b => let x := b; br k(x) }

/-- error: a flat block cannot declare labels -/
#guard_msgs in
example : Ord.Blk S [A] [] [A] := ssaBlock% [x] [k] { where { br k(x) } [] }

-- Reject an inverted telescope and a jump to a block with the wrong parameter type.
#guard_msgs (drop info) in
#check_failure (ssaBlock% [p] [out] { let (x, y) := p; br out(y) } :
  Ord.Blk S [.prod .unit .zero] [.zero, .unit] [.zero])
#guard_msgs (drop info) in
#check_failure (strictSSA% [] [out] { where { br k(()) } [k(x : .zero) => br out(x)] } :
  Ord.SRgn S [] [.zero])

end Silmaril.SSA.LabelSyntax.Ordinary
