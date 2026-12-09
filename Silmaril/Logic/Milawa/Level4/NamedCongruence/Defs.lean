module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs

/-! The named-call EQUAL congruence guards in ACL2 8.7.

- SHA-256 `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` [build/equal.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp)
- SHA-256 `2850a4ab8b65d8b6547c7d20e7bcf015d40e309184bf26b62b87e4b52972b6f6` [logic/proofp.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.NamedCongruence

open Formula (pequal por)

def equalTerm (a b : Term) : Term := .call "EQUAL" (.cons a (.cons b .nil))

def equalFormula (a b : Term) : Formula := pequal (equalTerm a b) (.quote .truth)

def under (side : Option Formula) (f : Formula) : Formula :=
  match side with
  | none => f
  | some p => por p f

def methodFor : Option Formula → String
  | none => "BUILD.EQUAL-BY-ARGS"
  | some _ => "BUILD.DISJOINED-EQUAL-BY-ARGS"

def argumentRows (side : Option Formula) (pairs : List (Term × Term)) : List Formula :=
  pairs.map fun (a,b) => under side (equalFormula a b)

def applicationEquality (name : String) (pairs : List (Term × Term)) : Formula :=
  let lhs := Term.call name (Arguments.ofList (pairs.map Prod.fst))
  let rhs := Term.call name (Arguments.ofList (pairs.map Prod.snd))
  equalFormula lhs rhs

def SourceGuard (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ claim.wellFormed ctx.hasArity = true ∧
    ∃ side : Option Formula, ∃ name : String, ∃ pairs : List (Term × Term),
      method = methodFor side ∧ claim = under side (applicationEquality name pairs) ∧
      premises = argumentRows side pairs

def zipArgs : Arguments → Arguments → Option (List (Term × Term))
  | .nil, .nil => some []
  | .cons a as, .cons b bs => ((a,b) :: ·) <$> zipArgs as bs
  | _, _ => none

def parseNamedCalls : Formula → Option (String × List (Term × Term))
  | pequal (.call "EQUAL" (.cons (.call name left) (.cons (.call _ right) .nil))) (.quote (.symbol "T")) =>
    (name, ·) <$> zipArgs left right
  | _ => none

def parseClaim : String → Formula → Option (Option Formula × String × List (Term × Term))
  | "BUILD.EQUAL-BY-ARGS", f => (none, ·) <$> parseNamedCalls f
  | "BUILD.DISJOINED-EQUAL-BY-ARGS", por p f => (some p, ·) <$> parseNamedCalls f
  | _, _ => none

/-- The source checks the claim's arities together with all ordered EQUAL rows.
Reconstructing the claim checks that the two named calls have the same head. -/
def sourceOk (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && claim.wellFormed ctx.hasArity &&
    match parseClaim method claim with
    | some (side, name, pairs) =>
      decide (method = methodFor side ∧ claim = under side (applicationEquality name pairs) ∧
        premises = argumentRows side pairs)
    | none => false

end Silmaril.Milawa.Level4.NamedCongruence
