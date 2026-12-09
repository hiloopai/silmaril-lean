module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! The negative-term cases and the two standardization guards from
ACL2 8.7 at bc6f4f49e81a0711214a8d91f0d06e0e084d2204.

- SHA-256 `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` [clauses/basic.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp)
- SHA-256 `9924f186deb762a3c1eff3560bc458d715660446a25594f0bbb312f38797fffd` [clauses/basic-bldrs.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.NegativeTerm

open Formula (pequal)
open AuxSplit (notTerm)

/-- Corresponds to `clause.negative-termp` and `clause.negative-term-guts`.
Every successful result is the operand of a source negation form. -/
def negativeGuts : Term → Option Term
  | .call "NOT" (.cons x .nil) => some x
  | .call "IF" (.cons x (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "T")) .nil))) =>
    some x
  | .call "EQUAL" (.cons (.quote (.symbol "NIL")) (.cons x .nil))
  | .call "IFF" (.cons (.quote (.symbol "NIL")) (.cons x .nil))
  | .call "EQUAL" (.cons x (.cons (.quote (.symbol "NIL")) .nil))
  | .call "IFF" (.cons x (.cons (.quote (.symbol "NIL")) .nil)) => some x
  | _ => none

def Target (method : String) (lhs rhs : Term) : Prop :=
  (method = "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" ∧
    ∃ a, negativeGuts lhs = some a ∧ rhs = notTerm a) ∨
  (method = "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR" ∧
    ∃ inner a, negativeGuts lhs = some inner ∧ negativeGuts inner = some a ∧ rhs = notTerm (notTerm a))

def SourceGuard (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ premises = [] ∧ ∃ lhs rhs, claim = pequal lhs rhs ∧
    lhs.wellFormed ctx.hasArity (fun _ => true) = true ∧ Target method lhs rhs

def target : String → Term → Option Term
  | "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR", lhs => negativeGuts lhs |>.map notTerm
  | "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR", lhs =>
    (negativeGuts lhs >>= negativeGuts).map (fun a => notTerm (notTerm a))
  | _, _ => none

/-- The local arity check visits the original negative term.
The wrapper supplies the arity of the canonical NOT call. -/
def sourceOk (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) : Bool :=
  extrasNil && match claim, premises with
  | pequal lhs rhs, [] =>
    lhs.wellFormed ctx.hasArity (fun _ => true) && decide (target method lhs = some rhs)
  | _, _ => false

end Silmaril.Milawa.Level4.NegativeTerm
