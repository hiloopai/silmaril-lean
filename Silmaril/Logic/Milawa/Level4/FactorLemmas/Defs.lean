module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! The two local factor lemmas of the ACL2 8.7 Milawa Level 4 dispatcher.

- SHA-256 `7d6df439778aaa499e4ac17205713d14827cd9811c72202ce4aaf3d2fedbc878` [clauses/if-lifting/factor-bldr.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp)
- SHA-256 `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` [defderiv/defderiv.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.FactorLemmas

open AuxSplit (Branches ifTerm literal)
open Formula (pequal por)

inductive Shape where
  | nonNil
  | nil

def Shape.method : Shape → String
  | .nonNil => "CLAUSE.FACTOR-BLDR-LEMMA-1"
  | .nil => "CLAUSE.FACTOR-BLDR-LEMMA-2"

def Shape.premises (s : Shape) (p : Formula) (b : Branches) (testValue result : Term) : List Formula :=
  let condition := match s with
    | .nonNil => literal testValue
    | .nil => pequal testValue (.quote .nil)
  let branch := match s with
    | .nonNil => b.yes
    | .nil => b.no
  [por p condition, por p (pequal b.test testValue), por p (pequal branch result)]

def Shape.unused (shape : Shape) (b : Branches) : Term :=
  match shape with
  | .nonNil => b.no
  | .nil => b.yes

def SourceGuard (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ s : Shape, ∃ p : Formula, ∃ b : Branches, ∃ testValue result : Term,
    method = s.method ∧ claim = por p (pequal (ifTerm b) result) ∧
      premises = s.premises p b testValue result ∧
      (s.unused b).wellFormed ctx.hasArity (fun _ => true) = true

def methodShape : String → Option Shape
  | "CLAUSE.FACTOR-BLDR-LEMMA-1" => some .nonNil
  | "CLAUSE.FACTOR-BLDR-LEMMA-2" => some .nil
  | _ => none

/-- The only supplied term in each generated recognizer is the unused branch. -/
def sourceOk (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && match methodShape method, claim, premises with
  | some s, por p (pequal (.call "IF" (.cons a (.cons b (.cons c .nil)))) result),
      [first, equality@(por _ (pequal _ testValue)), branch] =>
    let bs : Branches := ⟨a, b, c⟩
    decide ([first, equality, branch] = s.premises p bs testValue result) &&
      (s.unused bs).wellFormed ctx.hasArity (fun _ => true)
  | _, _, _ => false

end Silmaril.Milawa.Level4.FactorLemmas
