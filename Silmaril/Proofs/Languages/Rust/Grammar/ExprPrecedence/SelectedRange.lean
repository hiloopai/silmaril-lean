module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs
import all Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Range.Thms
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms

namespace Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser
open Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence

private theorem atRangeDot_iff {trees : List TokenTree} :
    atRangeDot trees = true ↔ RangeDotPrefix trees := by
  cases read : parseCompoundPunctuationPrefix trees with
  | none =>
    refine ⟨by simp [atRangeDot, read], ?_⟩
    rintro ⟨written, suffix, valid, _⟩
    rw [parseCompoundPunctuationPrefix_iff.mpr valid] at read
    contradiction
  | some found =>
    obtain ⟨written, suffix⟩ := found
    have kind : atRangeDot trees = true ↔ IsDotCompound written.kind := by
      cases k : written.kind <;> simp [atRangeDot, read, k, IsDotCompound]
    refine kind.trans ⟨fun dot => ⟨written, suffix, parseCompoundPunctuationPrefix_iff.mp read, dot⟩, ?_⟩
    rintro ⟨other, rest, valid, dot⟩
    rw [parseCompoundPunctuationPrefix_iff.mpr valid] at read
    cases read
    exact dot

private theorem noRangeDot {trees : List TokenTree} (h : ¬ RangeDotPrefix trees) :
    atRangeDot trees = false := by
  cases found : atRangeDot trees with
  | false => rfl
  | true => exact (h (atRangeDot_iff.mp found)).elim

private theorem rangeOperatorDot {trees rest : List TokenTree} {operator : RangeOperator}
    (h : RangeOperatorPrefix trees operator rest) : RangeDotPrefix trees := by
  cases h with
  | exclusive boundary => exact ⟨_, _, .dotDot boundary, .inl rfl⟩
  | inclusive => exact ⟨_, _, .dotDotEq, .inr (.inl rfl)⟩

private theorem rangeBoundary_false {trees : List TokenTree} (h : ¬ RangeBoundary trees) :
    rangeBoundary trees = false := by
  cases found : rangeBoundary trees with
  | false => rfl
  | true => exact (h (rangeBoundary_iff.mp found)).elim

private theorem noDotAtGroup {delimiter : Delimiter} {opening closing : Span}
    {children rest : List TokenTree} :
    ¬ RangeDotPrefix (.group delimiter opening closing children :: rest) := by
  rintro ⟨_, _, written, _⟩
  cases written

private theorem markedParenCons {opening closing : Span} {children rest : List TokenTree} :
    ParenRangeDot (.group .paren opening closing children :: rest) ↔
      ParenRangeDot children ∨ ParenRangeDot rest := by
  constructor
  · intro marked
    cases marked with
    | here dot => exact (noDotAtGroup dot).elim
    | child inner => exact .inl inner
    | later tail => exact .inr tail
  · rintro (inside | tail)
    · exact .child inside
    · exact .later tail

private theorem markedOtherCons {tree : TokenTree} {rest : List TokenTree}
    (notParen : ∀ opening closing children, tree ≠ .group .paren opening closing children) :
    ParenRangeDot (tree :: rest) ↔ RangeDotPrefix (tree :: rest) ∨ ParenRangeDot rest := by
  constructor
  · intro marked
    cases marked with
    | here dot => exact .inl dot
    | child inner => exact (notParen _ _ _ rfl).elim
    | later tail => exact .inr tail
  · rintro (dot | tail)
    · exact .here dot
    · exact .later tail

private theorem hasParenRangeDot_iff (trees : List TokenTree) :
    hasParenRangeDot trees = true ↔ ParenRangeDot trees := by
  cases trees with
  | nil =>
    refine ⟨by simp [hasParenRangeDot], ?_⟩
    intro marked
    cases marked with
    | here dot =>
      obtain ⟨_, _, written, _⟩ := dot
      cases written
  | cons tree rest =>
    cases tree with
    | leaf span token =>
      rw [hasParenRangeDot, Bool.or_eq_true, atRangeDot_iff, hasParenRangeDot_iff rest,
        markedOtherCons (by simp)] <;> intros <;> contradiction
    | group delimiter opening closing children =>
      cases delimiter with
      | paren =>
        rw [hasParenRangeDot, Bool.or_eq_true, hasParenRangeDot_iff children,
          hasParenRangeDot_iff rest, markedParenCons]
      | brace =>
        rw [hasParenRangeDot, Bool.or_eq_true, atRangeDot_iff, hasParenRangeDot_iff rest,
          markedOtherCons (by simp)]
        intro _ _ _ impossible
        injection impossible with delim
        cases delim
      | bracket =>
        rw [hasParenRangeDot, Bool.or_eq_true, atRangeDot_iff, hasParenRangeDot_iff rest,
          markedOtherCons (by simp)]
        intro _ _ _ impossible
        injection impossible with delim
        cases delim
termination_by sizeOf trees
decreasing_by all_goals simp_wf; omega

private theorem groupTokens_shape {trees : List TokenTree} {eof : Nat}
    {opening closing : Span} {inside rest : Cursor}
    (found : groupTokens .paren ⟨trees, eof⟩ = some (opening, closing, inside, rest)) :
    trees = .group .paren opening closing inside.trees :: rest.trees := by
  unfold groupTokens at found
  split at found
  · rename_i _ delimiter _ _ _ _ shape
    split at found
    · rename_i equal
      have h : delimiter = Delimiter.paren := by simpa using equal
      subst delimiter
      cases found
      exact shape
    · contradiction
  · contradiction

private theorem markedCall_sound {trees : List TokenTree} {opening closing : Span}
    {children rest : List TokenTree}
    (found : markedCall trees = some (opening, closing, children, rest)) :
    BeginsSelectedRangeCall trees := by
  unfold markedCall at found
  split at found
  · split at found
    · rename_i marked
      cases found
      exact ⟨_, _, _, _, _, _, rfl, (hasParenRangeDot_iff _).mp marked⟩
    · contradiction
  · contradiction

private theorem markedCall_none {trees : List TokenTree} (unmarked : ¬ BeginsSelectedRangeCall trees) :
    markedCall trees = none := by
  cases found : markedCall trees with
  | none => rfl
  | some call =>
    obtain ⟨_, _, _, _⟩ := call
    exact (unmarked (markedCall_sound found)).elim

private theorem markedQualifiedCall_none {trees : List TokenTree}
    (unmarked : ¬ BeginsSelectedQualifiedRangeCall trees) : markedQualifiedCall trees = false := by
  unfold markedQualifiedCall
  split
  · rename_i _ children _
    cases marked : hasParenRangeDot children with
    | false => rfl
    | true => exact (unmarked (.asTrait ((hasParenRangeDot_iff _).mp marked))).elim
  · rfl

private theorem pathName_ident_written {span : Span} {spelling : String} {name : Ident}
    {trees : List TokenTree} {eof : Nat} (written : FnTypeParamIdent span spelling name) :
    pathName ⟨.leaf span (.word spelling) :: trees, eof⟩ = .ok (.ident name, ⟨trees, eof⟩) := by
  have notKeyword : pathKeyword spelling = none := by
    unfold pathKeyword
    split <;> first | rfl | cases written <;> simp [isRust2024Reserved, rawIdentText] at *
  simp [pathName, notKeyword, punct, ident_written written eof, Except.map]

private theorem pathSegment_ident_written {span : Span} {spelling : String} {name : Ident}
    {trees : List TokenTree} {eof fuel : Nat} {context : PathContext}
    (written : FnTypeParamIdent span spelling name)
    (noSeparator : colonColon ⟨trees, eof⟩ = none)
    (noAngle : punct '<' ⟨trees, eof⟩ = none)
    (noParen : context = .ty → group .paren ⟨trees, eof⟩ = none) :
    Parser.pathSegment (parseTy fuel) fuel context ⟨.leaf span (.word spelling) :: trees, eof⟩ =
      .ok (⟨.ident name, none⟩, ⟨trees, eof⟩) := by
  cases context with
  | expr =>
    simp [Parser.pathSegment, pathName_ident_written written, noSeparator,
      show (PathContext.expr == .ty) = false from rfl, bind, Except.bind, pure, Except.pure]
  | ty =>
    simp [Parser.pathSegment, pathName_ident_written written, noSeparator, noAngle, noParen rfl,
      bind, Except.bind, pure, Except.pure]

private theorem singleTypePath_written {span : Span} {spelling : String} {name : Ident}
    {trees : List TokenTree} {eof fuel : Nat} (written : FnTypeParamIdent span spelling name)
    (noSeparator : colonColon ⟨trees, eof⟩ = none) (noAngle : punct '<' ⟨trees, eof⟩ = none)
    (noParen : group .paren ⟨trees, eof⟩ = none) :
    parsePath .ty (parseTy fuel) fuel ⟨.leaf span (.word spelling) :: trees, eof⟩ =
      .ok (⟨name.span, none, ⟨.ident name, none⟩, []⟩, ⟨trees, eof⟩) := by
  have noRoot : colonColon ⟨.leaf span (.word spelling) :: trees, eof⟩ = none := by
    cases trees <;> rfl
  simp [parsePath, noRoot, show (PathContext.ty == .expr) = false from rfl,
    pathSegment_ident_written written noSeparator noAngle (fun _ => noParen),
    pathSteps, noSeparator, segmentEnd, PathName.span, bind, Except.bind, pure, Except.pure]

private theorem qualifiedCallHead_written {fuel eof : Nat} {trees children rest : List TokenTree}
    {callee : QualifiedPath Ty} {opening closing : Span}
    (head : SelectedQualifiedCallHead fuel trees callee opening closing children rest) :
    markedCall trees = none ∧ markedQualifiedCall trees = true ∧
      parseQualifiedPath .expr (parseTy fuel) fuel ⟨trees, eof⟩ =
        .ok (callee, ⟨.group .paren opening closing children :: rest, eof⟩) := by
  cases head with
  | @asTrait fuel lt ty asWord traitName gt colonL colonR member opening closing ls gs cs
      selfSpelling traitSpelling memberSpelling selfIdent traitIdent memberIdent children rest
      selfName traitHead memberHead marked =>
    refine ⟨rfl, (hasParenRangeDot_iff _).mpr marked, ?_⟩
    let arguments := TokenTree.group .paren opening closing children :: rest
    let memberInput := TokenTree.leaf member (.word memberSpelling) :: arguments
    let colons := TokenTree.leaf colonL (.punct ':' .joint) :: .leaf colonR (.punct ':' cs) :: memberInput
    let greater := TokenTree.leaf gt (.punct '>' gs) :: colons
    let asInput := TokenTree.leaf asWord (.word "as") :: .leaf traitName (.word traitSpelling) :: greater
    have selfPath := singleTypePath_written (fuel := fuel) (eof := eof)
      (trees := asInput) selfName rfl rfl rfl
    have selfParsed :
        parseTy (fuel + 1) ⟨.leaf ty (.word selfSpelling) :: asInput, eof⟩ =
          .ok (.path selfIdent.span selfIdent [], ⟨asInput, eof⟩) := by
      simp [parseTy, punct, groupTokens, selfPath, bind, Except.bind, pure, Except.pure] <;> rfl
    have traitParsed := singleTypePath_written (fuel := fuel + 1) (eof := eof)
      (trees := greater) traitHead (by cases gs <;> rfl) rfl rfl
    have noStep : colonColon ⟨arguments, eof⟩ = none := by
      cases rest <;> rfl
    have memberParsed := pathSegment_ident_written (fuel := fuel + 1) (eof := eof)
      (context := .expr) (trees := arguments) memberHead noStep rfl (by intro h; cases h)
    have joined : colonColon ⟨colons, eof⟩ =
        some (⟨colonL.startByte, colonR.endByte⟩, ⟨memberInput, eof⟩) := rfl
    have noFurther : pathSteps (parseTy (fuel + 1)) .expr (fuel + 1) (fuel + 1) ⟨arguments, eof⟩ =
        .ok ([], ⟨arguments, eof⟩) := by
      rw [pathSteps]
      simp [noStep, pure, Except.pure]
    change parseQualifiedPath .expr (parseTy (fuel + 1)) (fuel + 1)
        ⟨.leaf lt (.punct '<' ls) :: .leaf ty (.word selfSpelling) :: asInput, eof⟩ = _
    unfold parseQualifiedPath
    simp [requirePunct, require, punct, selfParsed, word, asInput, traitParsed, greater,
      joined, memberInput, memberParsed, noFurther, segmentEnd, PathName.span,
      bind, Except.bind, pure, Except.pure] <;> rfl

private abbrev ChildStep (fuel : Nat) : Prop :=
  ∀ {eof : Nat} {trees rest : List TokenTree} {expr : RangeEnabledExpr},
    SelectedExprPrefix eof fuel trees expr rest →
      parseRangeEnabled fuel ⟨trees, eof⟩ = .ok (expr, ⟨rest, eof⟩)

private theorem callArguments_written {eof exprFuel listFuel : Nat} {trees : List TokenTree}
    {args : List (RangeEnabledExpr × Option Span)} (child : ChildStep exprFuel)
    (derives : SelectedCallArguments eof exprFuel listFuel trees args) :
    commaList (·.trees.isEmpty) "," (withFollowingComma (parseRangeEnabled exprFuel))
      listFuel ⟨trees, eof⟩ = .ok (args, ⟨[], eof⟩) := by
  induction listFuel generalizing trees args with
  | zero => cases derives
  | succ fuel ih =>
    cases derives with
    | empty => rfl
    | last inner =>
      simp [commaList, withFollowingComma, child inner, punct, bind, Except.bind, pure, Except.pure]
    | comma inner tail =>
      simp [commaList, withFollowingComma, child inner, punct, require, ih tail,
        bind, Except.bind, pure, Except.pure]

private theorem selectedParenMethods_stop {argFuel chainFuel eof : Nat}
    {receiver : SelectedRangeGroup} {trees : List TokenTree}
    (absent : ¬ BeginsSelectedParenMethod trees) :
    selectedParenMethods (parseRangeEnabled argFuel) argFuel chainFuel receiver ⟨trees, eof⟩ =
      .ok (receiver, ⟨trees, eof⟩) := by
  rw [selectedParenMethods]
  split
  · rename_i shape
    exact (absent (by
      change BeginsSelectedParenMethod (Cursor.trees ⟨trees, eof⟩)
      rw [shape]
      exact .method)).elim
  · rfl

private theorem selectedParenMethods_written {argFuel chainFuel eof count : Nat}
    {receiver result : SelectedRangeGroup} {trees rest : List TokenTree}
    (child : ChildStep argFuel)
    (derives : SelectedParenMethodsPrefix argFuel chainFuel receiver trees result rest count) :
    selectedParenMethods (parseRangeEnabled argFuel) argFuel chainFuel receiver ⟨trees, eof⟩ =
      .ok (result, ⟨rest, eof⟩) := by
  induction chainFuel generalizing receiver trees result rest count with
  | zero =>
    cases derives with
    | stop absent => exact selectedParenMethods_stop absent
  | succ fuel ih =>
    cases derives with
    | stop absent => exact selectedParenMethods_stop absent
    | next written arguments more =>
      rw [selectedParenMethods]
      simp [ident_written written eof, groupList, callArguments_written child arguments,
        ih more, bind, Except.bind, Except.map]

private theorem selectedTight_written {fuel eof : Nat} {trees rest : List TokenTree}
    {result : SelectedRangeOperand} (child : ChildStep fuel)
    (derives : SelectedTightPrefix eof fuel trees result rest) :
    selectedTight (parseRangeEnabled fuel) fuel ⟨trees, eof⟩ = .ok (result, ⟨rest, eof⟩) := by
  cases derives with
  | legacy unmarked tight =>
    obtain ⟨_, found⟩ := tight_written tight
    unfold selectedTight
    rw [markedCall_none unmarked.2.1, markedQualifiedCall_none unmarked.2.2]
    cases splitGroup : groupTokens .paren ⟨trees, eof⟩ with
    | none => simp [found, bind, Except.bind, pure, Except.pure]
    | some grouped =>
      obtain ⟨op, cl, inside, suffix⟩ := grouped
      have skip : hasParenRangeDot inside.trees = false := by
        cases seen : hasParenRangeDot inside.trees with
        | false => rfl
        | true =>
          exact (unmarked.1 ⟨op, cl, _, _, groupTokens_shape splitGroup,
            (hasParenRangeDot_iff _).mp seen⟩).elim
      simp [skip, found, bind, Except.bind, pure, Except.pure]
  | paren marked inner suffixChain =>
    simp [selectedTight, markedCall, markedQualifiedCall, groupTokens,
      (hasParenRangeDot_iff _).mpr marked, child inner,
      selectedParenMethods_written (eof := eof) child suffixChain,
      finish, bind, Except.bind, pure, Except.pure]
  | call name marked arguments =>
    simp [selectedTight, markedCall, (hasParenRangeDot_iff _).mpr marked, ident_written name eof, groupList,
      callArguments_written child arguments, bind, Except.bind, Except.map, pure, Except.pure]

  | @qualifiedCall _ _ _ _ _ _ _ qualified _ head arguments =>
    obtain ⟨notBare, marked, callee⟩ := qualifiedCallHead_written (eof := eof) head
    have named : hasNamedQualification qualified = true := by cases head <;> rfl
    simp [selectedTight, notBare, marked, callee, named, groupTokens, require, groupList,
      callArguments_written child arguments, bind, Except.bind, Except.map, pure, Except.pure]

private theorem rangeSlot_written {fuel eof : Nat} {trees afterOperator rest : List TokenTree}
    {start stop : Option SelectedRangeOperand} {operator : RangeOperator}
    (child : ChildStep fuel) (written : RangeOperatorPrefix trees operator afterOperator)
    (rhs : SelectedRangeEnd eof fuel operator afterOperator stop rest) :
    rangeSlot (selectedTight (parseRangeEnabled fuel) fuel) start ⟨trees, eof⟩ =
      .ok (.fromRange start operator stop, ⟨rest, eof⟩) := by
  have parsed := (parseRangeOperatorPrefix_iff (eofByte := eof)).mpr written
  cases rhs with
  | omitted exclusive boundary =>
    simp [rangeSlot, parsed, rangeBoundary_iff.mpr boundary, exclusive, bind, Except.bind,
      pure, Except.pure]
  | written notBoundary noDot tight boundary =>
    have found := selectedTight_written child tight
    simp [rangeSlot, parsed, rangeBoundary_false notBoundary, rejectRangeContinuation,
      noRangeDot noDot, found, rangeBoundary_iff.mpr boundary, bind, Except.bind, pure, Except.pure]

private theorem rangeEnabled_written {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof fuel trees expr rest) :
    parseRangeEnabled fuel ⟨trees, eof⟩ = .ok (expr, ⟨rest, eof⟩) := by
  induction fuel generalizing eof trees expr rest with
  | zero => cases derives
  | succ fuel ih =>
    have child : ChildStep fuel := fun h => ih h
    cases derives with
    | operand noLeadingDot tight noFollowingDot noAssign =>
      have found := selectedTight_written child tight
      simp [parseRangeEnabled, noRangeDot noLeadingDot, noRangeDot noFollowingDot,
        found, equals_none noAssign, bind, Except.bind, pure, Except.pure]
    | group noLeadingDot tight noFollowingDot noAssign =>
      have found := selectedTight_written child tight
      simp [parseRangeEnabled, noRangeDot noLeadingDot, noRangeDot noFollowingDot,
        found, equals_none noAssign, bind, Except.bind, pure, Except.pure]
    | assign noLeadingDot tight noFollowingDot equals right =>
      have found := selectedTight_written child tight
      obtain ⟨_, written⟩ := assignment_written eof equals
      simp [parseRangeEnabled, noRangeDot noLeadingDot, noRangeDot noFollowingDot, found,
        written, ih right, bind, Except.bind, pure, Except.pure]
    | range lhs written rhs =>
      have seesDot := atRangeDot_iff.mpr (rangeOperatorDot written)
      have slot (start : Option SelectedRangeOperand) := rangeSlot_written (start := start) child written rhs
      cases lhs with
      | omitted => simp [parseRangeEnabled, seesDot, slot]
      | written noDot tight =>
        have found := selectedTight_written child tight
        simp [parseRangeEnabled, noRangeDot noDot, found, seesDot, slot, bind, Except.bind]

public theorem expressionPrefix_ranges_of_derivation {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof fuel trees expr rest) :
    expressionPrefix .ranges fuel eof trees = .ok (expr, rest) := by
  simp [expressionPrefix, rangeEnabled_written derives, bind, Except.bind, pure, Except.pure]

public theorem expressionPrefix_ranges_paren_method_chain_of_child {fuel eof count : Nat}
    {opening closing : Span} {children afterParen rest : List TokenTree}
    {inner : RangeEnabledExpr} {receiver : SelectedRangeGroup}
    (marked : ParenRangeDot children)
    (child : SelectedExprPrefix closing.startByte fuel children inner [])
    (suffixChain : SelectedParenMethodsPrefix fuel fuel
      (.paren opening closing inner) afterParen receiver rest count)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    expressionPrefix .ranges (fuel + 1) eof (.group .paren opening closing children :: afterParen) =
      .ok (.group receiver, rest) :=
  expressionPrefix_ranges_of_derivation (.group noDotAtGroup (.paren marked child suffixChain) noDot noAssign)

public theorem expressionPrefix_ranges_paren_postfix_of_child {fuel eof : Nat}
    {opening closing : Span} {children afterParen rest : List TokenTree}
    {inner : RangeEnabledExpr} {receiver : SelectedRangeGroup}
    (marked : ParenRangeDot children)
    (child : SelectedExprPrefix closing.startByte fuel children inner [])
    (suffixStep : SelectedParenMethodPrefix fuel (.paren opening closing inner) afterParen receiver rest)
    (noMore : ¬ BeginsSelectedParenMethod rest)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    expressionPrefix .ranges (fuel + 1) eof (.group .paren opening closing children :: afterParen) =
      .ok (.group receiver, rest) := by
  have chain : ∃ count, SelectedParenMethodsPrefix fuel fuel
      (.paren opening closing inner) afterParen receiver rest count := by
    cases suffixStep with
    | omitted absent => exact ⟨0, .stop absent⟩
    | method written arguments =>
      cases fuel with
      | zero => cases arguments
      | succ fuel => exact ⟨1, .next written arguments (.stop noMore)⟩
  obtain ⟨_, derives⟩ := chain
  exact expressionPrefix_ranges_paren_method_chain_of_child marked child derives noDot noAssign

private theorem selectedParenMethods_count_le {argFuel chainFuel count : Nat}
    {receiver result : SelectedRangeGroup} {trees rest : List TokenTree}
    (derives : SelectedParenMethodsPrefix argFuel chainFuel receiver trees result rest count) :
    count ≤ chainFuel := by
  induction chainFuel generalizing receiver trees result rest count with
  | zero => cases derives; exact Nat.le_refl 0
  | succ fuel ih =>
    cases derives with
    | stop => exact Nat.zero_le _
    | next _ _ tail => exact Nat.succ_le_succ (ih tail)

public theorem selectedParenMethods_chainFuel_iff {argFuel oldFuel newFuel count : Nat}
    {receiver result : SelectedRangeGroup} {trees rest : List TokenTree}
    (derives : SelectedParenMethodsPrefix argFuel oldFuel receiver trees result rest count) :
    SelectedParenMethodsPrefix argFuel newFuel receiver trees result rest count ↔ count ≤ newFuel := by
  refine ⟨selectedParenMethods_count_le, ?_⟩
  induction oldFuel generalizing receiver trees result rest count newFuel with
  | zero =>
    cases derives with
    | stop absent => intro _; exact .stop absent
  | succ fuel ih =>
    intro enough
    cases derives with
    | stop absent => exact .stop absent
    | next written arguments tail =>
      cases newFuel with
      | zero => exact (Nat.not_succ_le_zero _ enough).elim
      | succ fuel => exact .next written arguments (ih tail (Nat.le_of_succ_le_succ enough))

public theorem expressionPrefix_ranges_call_of_arguments {fuel eof : Nat}
    {nameSpan opening closing : Span} {spelling : String} {callee : Ident}
    {children rest : List TokenTree} {args : List (RangeEnabledExpr × Option Span)}
    (name : FnTypeParamIdent nameSpan spelling callee) (marked : ParenRangeDot children)
    (arguments : SelectedCallArguments closing.startByte fuel fuel children args)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    expressionPrefix .ranges (fuel + 1) eof
      (.leaf nameSpan (.word spelling) :: .group .paren opening closing children :: rest) =
      .ok (.group (.call callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)), rest) := by
  have noLeading : ¬ RangeDotPrefix
      (.leaf nameSpan (.word spelling) :: .group .paren opening closing children :: rest) := by
    rintro ⟨_, _, written, _⟩
    cases written
  exact expressionPrefix_ranges_of_derivation (.group noLeading (.call name marked arguments) noDot noAssign)

public theorem expressionPrefix_ranges_qualified_call_of_arguments {fuel eof : Nat}
    {trees children rest : List TokenTree} {callee : QualifiedPath Ty} {opening closing : Span}
    {args : List (RangeEnabledExpr × Option Span)}
    (head : SelectedQualifiedCallHead fuel trees callee opening closing children rest)
    (arguments : SelectedCallArguments closing.startByte fuel fuel children args)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    expressionPrefix .ranges (fuel + 1) eof trees =
      .ok (.group (.qualifiedCall callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)), rest) := by
  have noLeading : ¬ RangeDotPrefix trees := by
    cases head
    rintro ⟨_, _, written, _⟩
    cases written
  exact expressionPrefix_ranges_of_derivation (.group noLeading (.qualifiedCall head arguments) noDot noAssign)

private theorem callArguments_enoughFuel {eof exprFuel listFuel : Nat} {trees : List TokenTree}
    {args : List (RangeEnabledExpr × Option Span)}
    (derives : SelectedCallArguments eof exprFuel listFuel trees args) :
    (args.filterMap Prod.snd).length < listFuel := by
  induction listFuel generalizing trees args with
  | zero => cases derives
  | succ fuel ih =>
    cases derives with
    | empty => simp
    | last _ => simp
    | comma _ tail => simpa using Nat.succ_lt_succ (ih tail)

public theorem selectedCallArguments_listFuel_iff {eof exprFuel oldFuel newFuel : Nat}
    {trees : List TokenTree} {args : List (RangeEnabledExpr × Option Span)}
    (derives : SelectedCallArguments eof exprFuel oldFuel trees args) :
    SelectedCallArguments eof exprFuel newFuel trees args ↔ (args.filterMap Prod.snd).length < newFuel := by
  refine ⟨callArguments_enoughFuel, ?_⟩
  induction oldFuel generalizing newFuel trees args with
  | zero => cases derives
  | succ oldFuel ih =>
    intro enough
    cases newFuel with
    | zero => exact (Nat.not_lt_zero _ enough).elim
    | succ fuel =>
      cases derives with
      | empty => exact .empty
      | last inner => exact .last inner
      | comma inner tail =>
        apply SelectedCallArguments.comma inner
        apply ih tail
        exact Nat.lt_of_succ_lt_succ (by simpa using enough)

public theorem expressionPrefix_ranges_iff {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (scope : SelectedExprInput fuel eof trees) :
    expressionPrefix .ranges fuel eof trees = .ok (expr, rest) ↔
      SelectedExprPrefix eof fuel trees expr rest := by
  refine ⟨?_, expressionPrefix_ranges_of_derivation⟩
  intro found
  obtain ⟨out, suffix, derives⟩ := scope
  rw [expressionPrefix_ranges_of_derivation derives] at found
  cases found
  exact derives

public theorem expressionWith_ranges_of_derivation {eof : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eof (8 * eof + 16) trees expr rest) :
    expressionWith .ranges eof trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ := by
  cases rest <;> simp [expressionWith, budget, rangeEnabled_written derives, finish,
    Cursor.span, diagnostic, bind, Except.bind, pure, Except.pure] <;> rfl

end Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
