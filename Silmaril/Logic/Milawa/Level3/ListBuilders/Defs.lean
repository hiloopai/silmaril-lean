module

public import Silmaril.Logic.Milawa.Level3.Defs

/-!
The four handwritten list builder guards in ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.

* `ACL2/levels/level3.lisp`, lines 56–59, dispatches to these guards.
  SHA-256 `1674b1f8e708b763a506c29ae9d2d22c165fdfb2b6083addca0aa6e278a0d865`.
* `ACL2/build/prop-list.lisp`, lines 389–403, 507–528 and 615–632,
  defines the two modus ponens list guards and multi-assoc expansion.
  SHA-256 `c6fdfb57102e1fffe05c15160e423a22d46f7e2ffd0a6eb89f1cec6bc2cdec56`.
* `ACL2/build/disjoined-subset.lisp`, lines 1098–1116, defines generic subset.
  SHA-256 `84829b3321db2de6e359d4f090600ef36800ff962b99d02bcfbf3d75cbd42b56`.
-/

@[expose] public section

namespace Silmaril.Milawa.Level3.ListBuilders

open Formula (por pnot)
open Level1 (disjoin)

/-- The right-associated disjunction of the ordered negated arguments and the final claim. -/
def negatedChain (args : List Formula) (claim : Formula) : Formula :=
  args.foldr (fun arg rest => por (pnot arg) rest) claim

/-- Read the right operands of premises with the same left disjunct, in order. -/
def disjoinedArgs (leftDisjunct : Formula) : List Formula → Option (List Formula)
  | [] => some []
  | .por lhs rhs :: rest =>
    if lhs = leftDisjunct then (disjoinedArgs leftDisjunct rest).map (rhs :: ·) else none
  | _ => none

/-- Exact local recognizers on typed appeals. The enclosing checker handles the
claim syntax and recursively checks child appeals. -/
def sourceOk (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  match method, claim, premises, extras with
  | .unsupported "BUILD.MODUS-PONENS-LIST", claim, base :: args, .inherited .none =>
    decide (base = negatedChain args claim)
  | .unsupported "BUILD.DISJOINED-MODUS-PONENS-LIST", .por p claim,
      .por q base :: premises, .inherited .none =>
    decide (q = p) &&
      (disjoinedArgs p premises).any (fun args => decide (base = negatedChain args claim))
  | .unsupported "BUILD.GENERIC-SUBSET", claim, [child], .subset (a :: as) (b :: bs) =>
    (b :: bs).all (fun f => f.wellFormed ctx.hasArity) &&
      (a :: as).all (fun f => decide (f ∈ b :: bs)) &&
      decide (claim = disjoin b bs ∧ child = disjoin a as)
  | .unsupported "BUILD.MULTI-ASSOC-EXPANSION", claim, [.por a p], .formulas (b :: bs) =>
    (b :: bs).all (fun f => f.wellFormed ctx.hasArity) &&
      decide (a ∈ b :: bs ∧ claim = por (disjoin b bs) p)
  | _, _, _, _ => false

/-- The source conditions on ordered premises and typed extras. In generic subset
the larger list is nonempty by membership of the head of the smaller list. -/
inductive SourceGuard (ctx : Context) :
    Level1.Method → Formula → List Formula → Extras → Prop where
  | modusPonensList (claim : Formula) (args : List Formula) :
      SourceGuard ctx (Level1.Method.ofName "BUILD.MODUS-PONENS-LIST")
        claim (negatedChain args claim :: args) .none
  | disjoinedModusPonensList (p claim : Formula) (args : List Formula) :
      SourceGuard ctx (Level1.Method.ofName "BUILD.DISJOINED-MODUS-PONENS-LIST")
        (por p claim) (por p (negatedChain args claim) :: args.map (por p)) .none
  | genericSubset {a b : Formula} {as bs : List Formula}
      (wellFormed : ∀ f ∈ b :: bs, f.wellFormed ctx.hasArity = true)
      (subset : ∀ f ∈ a :: as, f ∈ b :: bs) :
      SourceGuard ctx (Level1.Method.ofName "BUILD.GENERIC-SUBSET")
        (disjoin b bs) [disjoin a as] (.subset (a :: as) (b :: bs))
  | multiAssocExpansion {a p b : Formula} {bs : List Formula}
      (wellFormed : ∀ f ∈ b :: bs, f.wellFormed ctx.hasArity = true)
      (member : a ∈ b :: bs) :
      SourceGuard ctx (Level1.Method.ofName "BUILD.MULTI-ASSOC-EXPANSION")
        (por (disjoin b bs) p) [por a p] (.formulas (b :: bs))

end Silmaril.Milawa.Level3.ListBuilders
