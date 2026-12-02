module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! The two local IF evaluator builders in ACL2 8.7.

- SHA-256 `83fe746ce5438912657f9e22411e0dade656e934aaf9bcac06f98f2204c62840` [rewrite/evaluator-bldr.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator-bldr.lisp)
- SHA-256 `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` [defderiv/defderiv.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.EvalLemmas

open Formula (pequal)
open AuxSplit (Branches ifTerm)

inductive Shape where
  | nonNil (value : Object)
  | nil

def Shape.method : Shape → String
  | .nonNil _ => "EVAL-LEMMA-1-BLDR"
  | .nil => "EVAL-LEMMA-2-BLDR"

def Shape.premises (shape : Shape) (b : Branches) (result : Term) : List Formula :=
  match shape with
  | .nonNil value => [pequal b.test (.quote value), pequal b.yes result]
  | .nil => [pequal b.test (.quote .nil), pequal b.no result]

/-- The generated recognizer arity-checks the otherwise unused branch,
which is supplied as a term in the source builder. -/
def Shape.unused (shape : Shape) (b : Branches) : Term :=
  match shape with
  | .nonNil _ => b.no
  | .nil => b.yes

def Shape.conditionOk : Shape → Bool
  | .nonNil value => value != .nil
  | .nil => true

def Shape.Condition : Shape → Prop
  | .nonNil value => value ≠ .nil
  | .nil => True

def SourceGuard (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ shape : Shape, ∃ b : Branches, ∃ result : Term,
    method = shape.method ∧ claim = pequal (ifTerm b) result ∧
    premises = shape.premises b result ∧ (shape.unused b).wellFormed ctx.hasArity (fun _ => true) = true ∧
    shape.Condition

def matchShape : String → Object → Option Shape
  | "EVAL-LEMMA-1-BLDR", value => some (.nonNil value)
  | "EVAL-LEMMA-2-BLDR", .symbol "NIL" => some .nil
  | _, _ => none

def sourceOk (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && match claim, premises with
  | .pequal (.call "IF" (.cons a (.cons b (.cons c .nil)))) result,
      [first@(.pequal _ (.quote value)), second] =>
    match matchShape method value with
    | some s =>
      let bs : Branches := ⟨a,b,c⟩
      decide ([first, second] = s.premises bs result) &&
        (s.unused bs).wellFormed ctx.hasArity (fun _ => true) && s.conditionOk
    | none => false
  | _, _ => false

end Silmaril.Milawa.Level4.EvalLemmas
