module

public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs

/-! The four local `RW.CCSTEP-LEMMA` guards in ACL2 8.7.

- SHA-256 `37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18` [rewrite/ccsteps.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp)
- SHA-256 `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` [defderiv/defderiv.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.CCStepLemmas

open Formula (pequal por)
open ReplaceLiteral (literal)

def iffTerm (a b : Term) : Term := .call "IFF" (.cons a (.cons b .nil))
def equivalent (a b : Term) : Formula := pequal (iffTerm a b) (.quote .truth)

inductive Shape where
  | middle (left right : Formula)
  | atEnd (left : Formula)
  | atStart (right : Formula)
  | singleton (side : Formula)

def Shape.method : Shape → String
  | .middle .. => "RW.CCSTEP-LEMMA-1"
  | .atEnd _ => "RW.CCSTEP-LEMMA-2"
  | .atStart _ => "RW.CCSTEP-LEMMA-3"
  | .singleton _ => "RW.CCSTEP-LEMMA-4"

def Shape.claim (shape : Shape) (a : Term) : Formula :=
  match shape with
  | .middle l r => por (por (literal a) l) r
  | .atEnd p | .atStart p | .singleton p => por (literal a) p

def Shape.premises (shape : Shape) (a b : Term) : List Formula :=
  let row := equivalent a b
  match shape with
  | .middle l r => [por l (por (literal b) r), por (por l r) row]
  | .atEnd l => [por l (literal b), por l row]
  | .atStart r => [por (literal b) r, por r row]
  | .singleton p => [literal b, por p row]

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ shape : Shape, ∃ a b : Term,
    method = shape.method ∧ claim = shape.claim a ∧ premises = shape.premises a b

def matchClaim : String → Formula → Option (Shape × Term)
  | "RW.CCSTEP-LEMMA-1", .por (.por (.pnot (.pequal a (.quote (.symbol "NIL")))) l) r =>
    some (.middle l r, a)
  | "RW.CCSTEP-LEMMA-2", .por (.pnot (.pequal a (.quote (.symbol "NIL")))) l =>
    some (.atEnd l, a)
  | "RW.CCSTEP-LEMMA-3", .por (.pnot (.pequal a (.quote (.symbol "NIL")))) r =>
    some (.atStart r, a)
  | "RW.CCSTEP-LEMMA-4", .por (.pnot (.pequal a (.quote (.symbol "NIL")))) p =>
    some (.singleton p, a)
  | _, _ => none

/-- The source guards have proof-only inputs, NIL extras, and two ordered children. -/
def sourceOk (method : String) (claim : Formula) (premises : List Formula) (extrasNil : Bool) : Bool :=
  extrasNil && match matchClaim method claim, premises with
  | some (s, a), [oldClause, row@(.por _ (.pequal (.call "IFF" (.cons _ (.cons b .nil)))
      (.quote (.symbol "T"))))] => decide ([oldClause, row] = s.premises a b)
  | _, _ => false

end Silmaril.Milawa.Level4.CCStepLemmas
