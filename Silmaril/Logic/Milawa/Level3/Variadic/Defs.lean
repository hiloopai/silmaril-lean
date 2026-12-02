module

public import Silmaril.Logic.Milawa.Level3.Defs

@[expose] public section

namespace Silmaril.Milawa.Level3.Variadic

inductive Rule where
  | modusPonensList | disjoinedModusPonensList | genericSubset | multiAssocExpansion
  deriving DecidableEq, Repr

def ofName : String → Option Rule
  | "BUILD.MODUS-PONENS-LIST" => some .modusPonensList
  | "BUILD.DISJOINED-MODUS-PONENS-LIST" => some .disjoinedModusPonensList
  | "BUILD.GENERIC-SUBSET" => some .genericSubset
  | "BUILD.MULTI-ASSOC-EXPANSION" => some .multiAssocExpansion
  | _ => none

def hypotheses (result : Formula) (parts : List Formula) : Formula :=
  parts.foldr (fun p rest => .por (.pnot p) rest) result

def disjoin : List Formula → Option Formula
  | [] => none
  | f :: fs => some (Level1.disjoin f fs)

def removePrefix (p : Formula) : Formula → Option Formula
  | .por q f => if p = q then some f else none
  | _ => none

def check (ctx : Context) (rule : Rule) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  match rule, premises, extras with
  | .modusPonensList, first :: rest, .inherited .none =>
    decide (first = hypotheses claim rest)
  | .disjoinedModusPonensList, first :: rest, .inherited .none =>
    match claim with
    | .por p goal => match rest.mapM (removePrefix p) with
      | some tails => decide (first = .por p (hypotheses goal tails))
      | none => false
    | _ => false
  | .genericSubset, [first], .subset as bs =>
    decide (disjoin as = some first) && decide (disjoin bs = some claim) &&
      as.all (bs.contains ·) && bs.all (Formula.wellFormed ctx.hasArity)
  | .multiAssocExpansion, [.por a p], .formulas as =>
    match disjoin as with
    | some result => decide (claim = .por result p) && as.contains a &&
        as.all (Formula.wellFormed ctx.hasArity)
    | none => false
  | _, _, _ => false

/-- The four source recognizer contracts on typed extras and ordered child conclusions. -/
def SourceAccepts (ctx : Context) (rule : Rule) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Prop :=
  match rule, premises, extras with
  | .modusPonensList, first :: rest, .inherited .none =>
    first = hypotheses claim rest
  | .disjoinedModusPonensList, first :: rest, .inherited .none =>
    ∃ p goal tails, claim = .por p goal ∧ rest = tails.map (.por p) ∧
      first = .por p (hypotheses goal tails)
  | .genericSubset, [first], .subset as bs =>
    disjoin as = some first ∧ disjoin bs = some claim ∧
      (∀ a ∈ as, a ∈ bs) ∧ ∀ b ∈ bs, b.wellFormed ctx.hasArity = true
  | .multiAssocExpansion, [.por a p], .formulas as =>
    ∃ result, disjoin as = some result ∧ claim = .por result p ∧
      a ∈ as ∧ ∀ f ∈ as, f.wellFormed ctx.hasArity = true
  | _, _, _ => False

end Silmaril.Milawa.Level3.Variadic
