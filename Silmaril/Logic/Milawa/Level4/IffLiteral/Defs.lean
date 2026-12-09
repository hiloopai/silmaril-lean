module

public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs

/-! Local guards for IFF substitution and the two IFF clause-update lemmas
from ACL2 8.7 at bc6f4f49e81a0711214a8d91f0d06e0e084d2204.

- SHA-256 `9924f186deb762a3c1eff3560bc458d715660446a25594f0bbb312f38797fffd` [clauses/basic-bldrs.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp)
- SHA-256 `7873ef40f17baedf7d568f7934062ea14cded8568621112bfcbc7ec1d90f70e4` [clauses/update-clause-iff-bldr.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-iff-bldr.lisp)
- SHA-256 `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` [defderiv/defderiv.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.IffLiteral

open Formula (pequal por)
open ReplaceLiteral (literal)

def iffTerm (a b : Term) : Term := .call "IFF" (.cons a (.cons b .nil))

def equivalent (a b : Term) : Formula := pequal (iffTerm a b) (.quote .truth)

inductive Shape where
  | plain
  | disjoined (side : Formula)
  | updateLast (side : Formula)
  | updateMiddle (side tail : Formula)

def Shape.method : Shape → String
  | .plain => "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR"
  | .disjoined _ => "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR"
  | .updateLast _ => "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR"
  | .updateMiddle _ _ => "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR"

def Shape.claim (shape : Shape) (a : Term) : Formula :=
  match shape with
  | .plain => literal a
  | .disjoined p => por p (literal a)
  | .updateLast p => por (literal a) p
  | .updateMiddle p q => por (por (literal a) p) q

def Shape.premises (shape : Shape) (a b : Term) : List Formula :=
  match shape with
  | .plain => [literal b, equivalent a b]
  | .disjoined p => [por p (literal b), por p (equivalent a b)]
  | .updateLast p => [por p (literal b), equivalent a b]
  | .updateMiddle p q => [por p (por (literal b) q), equivalent a b]

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ shape : Shape, ∃ a b : Term,
    method = shape.method ∧ claim = shape.claim a ∧ premises = shape.premises a b

def matchClaim : String → Formula → Option (Shape × Term)
  | "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR", .pnot (.pequal a (.quote (.symbol "NIL"))) =>
    some (.plain, a)
  | "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR",
      .por p (.pnot (.pequal a (.quote (.symbol "NIL")))) =>
    some (.disjoined p, a)
  | "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR", .por (.pnot (.pequal a (.quote (.symbol "NIL")))) p =>
    some (.updateLast p, a)
  | "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR",
      .por (.por (.pnot (.pequal a (.quote (.symbol "NIL")))) p) q =>
    some (.updateMiddle p q, a)
  | _, _ => none

def iffRight : Formula → Option Term
  | .pequal (.call "IFF" (.cons _ (.cons b .nil))) (.quote (.symbol "T")) => some b
  | _ => none

def Shape.rowRight (shape : Shape) (row : Formula) : Option Term :=
  match shape, row with
  | .disjoined _, .por _ eq => iffRight eq
  | .disjoined _, _ => none
  | _, _ => iffRight row

/-- These four generated recognizers take only proof inputs. -/
def sourceOk (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && match matchClaim method claim, premises with
  | some (shape, a), [p, row] =>
    match shape.rowRight row with
    | some b => decide ([p, row] = shape.premises a b)
    | none => false
  | _, _ => false

end Silmaril.Milawa.Level4.IffLiteral
