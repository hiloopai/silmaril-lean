module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Defs

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- One of the longest dot compounds, including the excluded ellipsis.
A written prefix commits the selected production to the range slot. -/
def RangeDotPrefix (trees : List TokenTree) : Prop :=
  ∃ written suffix, CompoundPunctuationPrefix trees written suffix ∧ IsDotCompound written.kind

/-- A dot compound reachable through siblings and parenthesis children. The
other delimiters are opaque for this lookahead. -/
inductive ParenRangeDot : List TokenTree → Prop where
  | here {trees : List TokenTree} : RangeDotPrefix trees → ParenRangeDot trees
  | later {tree : TokenTree} {rest : List TokenTree} :
      ParenRangeDot rest → ParenRangeDot (tree :: rest)
  | child {opening closing : Span} {children rest : List TokenTree} :
      ParenRangeDot children → ParenRangeDot (.group .paren opening closing children :: rest)

/-- Only a marked parenthesis at the head of the tight operand is selected. -/
def BeginsSelectedRangeGroup (trees : List TokenTree) : Prop :=
  ∃ opening closing children rest,
    trees = .group .paren opening closing children :: rest ∧ ParenRangeDot children

/-- A word followed immediately by a marked parenthesis group. Identifier
legality is checked in the call production after this selection. -/
def BeginsSelectedRangeCall (trees : List TokenTree) : Prop :=
  ∃ nameSpan spelling opening closing children rest,
    trees = .leaf nameSpan (.word spelling) :: .group .paren opening closing children :: rest ∧
      ParenRangeDot children

/-- The fixed marked argument envelope of `<T as Trait>::f(...)`.
Spelling validity belongs to the qualified callee grammar. -/
inductive BeginsSelectedQualifiedRangeCall : List TokenTree → Prop where
  | asTrait {lt ty asWord traitName gt colonL colonR member opening closing : Span}
      {ls gs cs : Spacing} {selfSpelling traitSpelling memberSpelling : String}
      {children rest : List TokenTree} (marked : ParenRangeDot children) :
      BeginsSelectedQualifiedRangeCall
        (.leaf lt (.punct '<' ls) :: .leaf ty (.word selfSpelling) :: .leaf asWord (.word "as") ::
          .leaf traitName (.word traitSpelling) :: .leaf gt (.punct '>' gs) :: .leaf colonL (.punct ':' .joint) ::
          .leaf colonR (.punct ':' cs) :: .leaf member (.word memberSpelling) ::
          .group .paren opening closing children :: rest)

/-- One existing qualified path with bare self, trait and member names,
followed by a marked argument group. A positive fuel index admits the
bare self type. All three written names use the ordinary identifier rules. -/
inductive SelectedQualifiedCallHead :
    Nat → List TokenTree → QualifiedPath Ty → Span → Span → List TokenTree → List TokenTree → Prop where
  | asTrait {fuel : Nat} {lt ty asWord traitName gt colonL colonR member opening closing : Span}
      {ls gs cs : Spacing} {selfSpelling traitSpelling memberSpelling : String}
      {selfIdent traitIdent memberIdent : Ident} {children rest : List TokenTree}
      (selfName : FnTypeParamIdent ty selfSpelling selfIdent)
      (traitHead : FnTypeParamIdent traitName traitSpelling traitIdent)
      (memberHead : FnTypeParamIdent member memberSpelling memberIdent)
      (marked : ParenRangeDot children) :
      SelectedQualifiedCallHead (fuel + 1)
        (.leaf lt (.punct '<' ls) :: .leaf ty (.word selfSpelling) :: .leaf asWord (.word "as") ::
          .leaf traitName (.word traitSpelling) :: .leaf gt (.punct '>' gs) :: .leaf colonL (.punct ':' .joint) ::
          .leaf colonR (.punct ':' cs) :: .leaf member (.word memberSpelling) ::
          .group .paren opening closing children :: rest)
        ⟨⟨lt.startByte, memberIdent.span.endByte⟩, lt, .path selfIdent.span selfIdent [],
          some (asWord, ⟨traitIdent.span, none, ⟨.ident traitIdent, none⟩, []⟩), gt,
          ⟨⟨colonL.startByte, colonR.endByte⟩, ⟨.ident memberIdent, none⟩⟩, []⟩ opening closing children rest

mutual

/-- A legacy tight operand or a complete selected child at the closing
delimiter's byte, with the original outer suffix. -/
inductive SelectedTightPrefix :
    Nat → Nat → List TokenTree → SelectedRangeOperand → List TokenTree → Prop where
  | legacy {eofByte fuel : Nat} {trees rest : List TokenTree} {expr : Expr}
      (unmarked : ¬ BeginsSelectedRangeGroup trees ∧ ¬ BeginsSelectedRangeCall trees ∧
        ¬ BeginsSelectedQualifiedRangeCall trees)
      (tight : ProductionTightExprPrefix eofByte fuel trees expr rest) :
      SelectedTightPrefix eofByte fuel trees (.inl expr) rest
  | paren {eofByte fuel : Nat} {opening closing : Span} {children rest : List TokenTree}
      {expr : RangeEnabledExpr} (marked : ParenRangeDot children)
      (inner : SelectedExprPrefix closing.startByte fuel children expr []) :
      SelectedTightPrefix eofByte fuel (.group .paren opening closing children :: rest)
        (.inr (.paren opening closing expr)) rest

  | call {eofByte fuel : Nat} {nameSpan opening closing : Span} {spelling : String}
      {callee : Ident} {children rest : List TokenTree} {args : List (RangeEnabledExpr × Option Span)}
      (name : FnTypeParamIdent nameSpan spelling callee) (marked : ParenRangeDot children)
      (arguments : SelectedCallArguments closing.startByte fuel fuel children args) :
      SelectedTightPrefix eofByte fuel
        (.leaf nameSpan (.word spelling) :: .group .paren opening closing children :: rest)
        (.inr (.call callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd))) rest

  | qualifiedCall {eofByte fuel : Nat} {trees children rest : List TokenTree}
      {opening closing : Span} {callee : QualifiedPath Ty} {args : List (RangeEnabledExpr × Option Span)}
      (head : SelectedQualifiedCallHead fuel trees callee opening closing children rest)
      (arguments : SelectedCallArguments closing.startByte fuel fuel children args) :
      SelectedTightPrefix eofByte fuel trees
        (.inr (.qualifiedCall callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd))) rest

/-- A complete ordered argument list at the child EOF. Expression fuel is
shared across arguments. List fuel decreases after each written comma. -/
inductive SelectedCallArguments :
    Nat → Nat → Nat → List TokenTree → List (RangeEnabledExpr × Option Span) → Prop where
  | empty {eofByte exprFuel listFuel : Nat} :
      SelectedCallArguments eofByte exprFuel (listFuel + 1) [] []
  | last {eofByte exprFuel listFuel : Nat} {tree : TokenTree} {trees : List TokenTree}
      {arg : RangeEnabledExpr} (inner : SelectedExprPrefix eofByte exprFuel (tree :: trees) arg []) :
      SelectedCallArguments eofByte exprFuel (listFuel + 1) (tree :: trees) [(arg, none)]
  | comma {eofByte exprFuel listFuel : Nat} {tree : TokenTree} {trees afterComma : List TokenTree}
      {arg : RangeEnabledExpr} {span : Span} {spacing : Spacing}
      {args : List (RangeEnabledExpr × Option Span)}
      (inner : SelectedExprPrefix eofByte exprFuel (tree :: trees) arg
        (.leaf span (.punct ',' spacing) :: afterComma))
      (tail : SelectedCallArguments eofByte exprFuel listFuel afterComma args) :
      SelectedCallArguments eofByte exprFuel (listFuel + 1) (tree :: trees) ((arg, some span) :: args)

/-- The lower endpoint, read through the selected tight operand layer. -/
inductive SelectedRangeStart :
    Nat → Nat → List TokenTree → Option SelectedRangeOperand → List TokenTree → Prop where
  | omitted {eofByte fuel : Nat} {trees : List TokenTree} :
      SelectedRangeStart eofByte fuel trees none trees
  | written {eofByte fuel : Nat} {trees dots : List TokenTree} {start : SelectedRangeOperand}
      (noDot : ¬ RangeDotPrefix trees)
      (tight : SelectedTightPrefix eofByte fuel trees start dots) :
      SelectedRangeStart eofByte fuel trees (some start) dots

/-- The upper endpoint must finish at a declared boundary. A missing one is
allowed for an exclusive operator. A second dot compound cannot start it. -/
inductive SelectedRangeEnd :
    Nat → Nat → RangeOperator → List TokenTree → Option SelectedRangeOperand → List TokenTree → Prop where
  | omitted {eofByte fuel : Nat} {trees : List TokenTree} {operator : RangeOperator}
      (exclusive : operator.kind = .exclusive) (boundary : RangeBoundary trees) :
      SelectedRangeEnd eofByte fuel operator trees none trees
  | written {eofByte fuel : Nat} {trees rest : List TokenTree} {operator : RangeOperator}
      {stop : SelectedRangeOperand} (notBoundary : ¬ RangeBoundary trees) (noDot : ¬ RangeDotPrefix trees)
      (tight : SelectedTightPrefix eofByte fuel trees stop rest) (boundary : RangeBoundary rest) :
      SelectedRangeEnd eofByte fuel operator trees (some stop) rest

/-- Assignment above a single range slot at each selected sibling level.
A marked tight parenthesis or scoped call can restart selected expression parsing. -/
inductive SelectedExprPrefix :
    Nat → Nat → List TokenTree → RangeEnabledExpr → List TokenTree → Prop where
  | operand {eofByte fuel : Nat} {trees rest : List TokenTree} {expr : Expr}
      (noLeadingDot : ¬ RangeDotPrefix trees)
      (tight : SelectedTightPrefix eofByte fuel trees (.inl expr) rest)
      (noFollowingDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
      SelectedExprPrefix eofByte (fuel + 1) trees (.operand expr) rest
  | group {eofByte fuel : Nat} {trees rest : List TokenTree} {grouped : SelectedRangeGroup}
      (noLeadingDot : ¬ RangeDotPrefix trees)
      (tight : SelectedTightPrefix eofByte fuel trees (.inr grouped) rest)
      (noFollowingDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
      SelectedExprPrefix eofByte (fuel + 1) trees (.group grouped) rest
  | assign {eofByte fuel : Nat} {trees afterLhs afterEquals rest : List TokenTree} {lhs : Expr}
      {rhs : RangeEnabledExpr} (noLeadingDot : ¬ RangeDotPrefix trees)
      (tight : SelectedTightPrefix eofByte fuel trees (.inl lhs) afterLhs)
      (noFollowingDot : ¬ RangeDotPrefix afterLhs) (equals : AssignmentToken afterLhs afterEquals)
      (right : SelectedExprPrefix eofByte fuel afterEquals rhs rest) :
      SelectedExprPrefix eofByte (fuel + 1) trees
        (.assign ⟨lhs.span.startByte, rhs.span.endByte⟩ lhs rhs) rest
  | range {eofByte fuel : Nat} {trees dots afterOperator rest : List TokenTree}
      {start stop : Option SelectedRangeOperand} {operator : RangeOperator}
      (lhs : SelectedRangeStart eofByte fuel trees start dots)
      (written : RangeOperatorPrefix dots operator afterOperator)
      (rhs : SelectedRangeEnd eofByte fuel operator afterOperator stop rest) :
      SelectedExprPrefix eofByte (fuel + 1) trees (.fromRange start operator stop) rest

end

/-- A derivable input at the supplied production fuel. -/
def SelectedExprInput (fuel eofByte : Nat) (trees : List TokenTree) : Prop :=
  ∃ expr rest, SelectedExprPrefix eofByte fuel trees expr rest

end Silmaril.Languages.Rust.Grammar
