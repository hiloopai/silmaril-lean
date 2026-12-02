module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! The local `CLAUSE.OBVIOUS-TERM-BLDR` guard in ACL2 8.7.

- SHA-256 `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` [clauses/basic.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp)
- SHA-256 `b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1` [clauses/clean-clauses.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp)
- SHA-256 `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` [build/equal.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.ObviousTerm

open AuxSplit (ifTerm notTerm literal)

def nilBranch : Term := ifTerm ⟨.quote .nil, .quote .nil, .quote .truth⟩

def reflexiveNil (name : String) : Term := .call name (.cons (.quote .nil) (.cons (.quote .nil) .nil))

/-- The source negative recognizer has four distinct terms with NIL as its operand.
Both orientations of EQUAL and IFF have the same syntax when both operands are NIL. -/
def negationsOfNil : List Term :=
  [notTerm (.quote .nil), nilBranch, reflexiveNil "EQUAL", reflexiveNil "IFF"]

def Obvious (t : Term) : Prop :=
  (∃ value, t = .quote value ∧ value ≠ .nil) ∨ t ∈ negationsOfNil

def obvious : Term → Bool
  | .quote value => value != .nil
  | t => negationsOfNil.contains t

def SourceGuard (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  method = "CLAUSE.OBVIOUS-TERM-BLDR" ∧ extrasNil = true ∧ premises = [] ∧
    ∃ t, claim = literal t ∧ t.wellFormed ctx.hasArity (fun _ => true) = true ∧ Obvious t

def sourceOk (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  method == "CLAUSE.OBVIOUS-TERM-BLDR" && extrasNil &&
    match claim, premises with
    | .pnot (.pequal t (.quote (.symbol "NIL"))), [] =>
      t.wellFormed ctx.hasArity (fun _ => true) && obvious t
    | _, _ => false

end Silmaril.Milawa.Level4.ObviousTerm
