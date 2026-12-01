module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi.Thms
import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Thms
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms
import Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Thms

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem parseAbi_sound {trees rest : List TokenTree} {abi : Option ExternAbi}
    (h : parseAbi trees = .ok (abi, rest)) :
    ∃ tokens, ExternAbiTokens tokens abi ∧ trees = tokens ++ rest := by
  unfold parseAbi at h
  split at h
  · rename_i span kind spelling suffix
    cases kind <;> simp only [bind, Except.bind, pure, Except.pure, throw] at h
    case string =>
      split at h
      · rename_i quote
        cases h
        exact ⟨_, .ordinary (by simpa using quote), rfl⟩
      · contradiction
    case rawString =>
      split at h
      · rename_i ending
        cases h
        exact ⟨_, .raw (by simpa using ending), rfl⟩
      · contradiction
    all_goals contradiction
  · cases h
    exact ⟨[], .omitted, rfl⟩

private theorem parseAbi_complete {tokens children rest : List TokenTree}
    {abi : Option ExternAbi} {openBrace closeBrace : Span} (h : ExternAbiTokens tokens abi) :
    parseAbi (tokens ++ .group .brace openBrace closeBrace children :: rest) =
      .ok (abi, .group .brace openBrace closeBrace children :: rest) := by
  cases h with
  | omitted => rfl
  | ordinary quote =>
    simp [parseAbi, bind, Except.bind, pure, Except.pure, String.back] at quote ⊢
    exact quote
  | raw ending =>
    rcases ending with quote | hash <;>
      simp_all [parseAbi, bind, Except.bind, pure, Except.pure, String.back]

private theorem noSeparator_iff {trees : List TokenTree} :
    (splitSimplePathSeparator trees).isSome = false ↔
      ¬ ∃ span rest, SimplePathSeparator trees span rest := by
  constructor
  · rintro h ⟨_, _, separator⟩
    cases separator
    contradiction
  · intro h
    unfold splitSimplePathSeparator
    split
    · unfold pathSeparatorSpan
      split
      · exact False.elim (h ⟨_, _, .colons⟩)
      · rfl
    · rfl

private theorem parseForeignParamPattern_sound {eofByte : Nat} {trees rest : List TokenTree}
    {pattern : ForeignParamPattern} (h : parseForeignParamPattern Parser.externMemberParsers eofByte trees = .ok (pattern, rest)) :
    ForeignParamPatternPrefix productionForeignMemberGrammar eofByte trees pattern rest := by
  unfold parseForeignParamPattern at h
  split at h
  · cases h
    exact .wildcard
  · rename_i span suffix
    cases parsed : Parser.identPrefix eofByte suffix <;>
      simp [parsed, bind, Except.bind, throw] at h
  · rename_i span spelling suffix noWildcard noMut
    cases parsed : Parser.identPrefix eofByte (.leaf span (.word spelling) :: suffix) with
    | error => simp [parsed, bind, Except.bind] at h
    | ok result =>
      obtain ⟨name, remainder⟩ := result
      simp only [parsed, bind, Except.bind] at h
      cases h
      exact .named noWildcard noMut parsed
  · contradiction

private theorem parseForeignParamPattern_complete {eofByte : Nat} {trees rest : List TokenTree}
    {pattern : ForeignParamPattern}
    (h : ForeignParamPatternPrefix productionForeignMemberGrammar eofByte trees pattern rest) :
    parseForeignParamPattern Parser.externMemberParsers eofByte trees = .ok (pattern, rest) := by
  cases h with
  | wildcard => rfl
  | named _ _ parsed =>
    simp only [productionForeignMemberGrammar] at parsed
    simp [parseForeignParamPattern, parsed, bind, Except.bind, pure, Except.pure]

private theorem parseForeignParam_sound {eofByte : Nat} {trees rest : List TokenTree}
    {param : ForeignParam} (h : parseForeignParam Parser.externMemberParsers eofByte trees = .ok (param, rest)) :
    ForeignParamPrefix productionForeignMemberGrammar eofByte trees param rest := by
  unfold parseForeignParam at h
  cases parsed : parseForeignParamPattern Parser.externMemberParsers eofByte trees with
  | error => simp [parsed, bind, Except.bind] at h
  | ok result =>
    obtain ⟨pattern, afterPattern⟩ := result
    simp only [parsed, bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i notJoint
      split at h
      · rename_i colon spacing afterColon
        cases typed : Parser.typePrefix eofByte afterColon with
        | error => simp [typed] at h
        | ok result =>
          obtain ⟨ty, suffix⟩ := result
          simp only [typed] at h
          cases h
          exact .param (parseForeignParamPattern_sound parsed)
            (noSeparator_iff.mp (by simpa using notJoint)) typed
      · contradiction

private theorem parseForeignParam_complete {eofByte : Nat} {trees rest : List TokenTree}
    {param : ForeignParam} (h : ForeignParamPrefix productionForeignMemberGrammar eofByte trees param rest) :
    parseForeignParam Parser.externMemberParsers eofByte trees = .ok (param, rest) := by
  cases h with
  | param pattern singleColon typed =>
    simp only [productionForeignMemberGrammar] at typed
    simp [parseForeignParam, parseForeignParamPattern_complete pattern, noSeparator_iff.mpr singleColon,
      typed, bind, Except.bind, pure, Except.pure]

private theorem addForeignParamName_sound {seen next : List String} {pattern : ForeignParamPattern}
    (h : addForeignParamName seen pattern = .ok next) : ForeignParamNames seen pattern next := by
  cases pattern with
  | wildcard => cases h; exact .wildcard
  | named name =>
    by_cases duplicate : name.text ∈ seen
    · simp [addForeignParamName, duplicate] at h
    · simp [addForeignParamName, duplicate] at h
      cases h
      exact .named duplicate

private theorem addForeignParamName_complete {seen next : List String} {pattern : ForeignParamPattern}
    (h : ForeignParamNames seen pattern next) : addForeignParamName seen pattern = .ok next := by
  cases h with
  | wildcard => rfl
  | named fresh => simp [addForeignParamName, fresh]

private theorem foreignVariadicDots_sound {trees : List TokenTree} {marker : ForeignVariadic}
    (h : foreignVariadicDots trees = some marker) : ForeignVariadicDots trees marker := by
  unfold foreignVariadicDots at h
  split at h
  · split at h
    · cases h; exact .marker
    · cases h; exact .trailingComma
    · contradiction
  · contradiction

private theorem foreignVariadicDots_complete {trees : List TokenTree} {marker : ForeignVariadic}
    (h : ForeignVariadicDots trees marker) : foreignVariadicDots trees = some marker := by
  cases h <;> rfl

private theorem foreignVariadicSuffix_sound {eofByte : Nat} {trees : List TokenTree}
    {marker : ForeignVariadic} (h : foreignVariadicSuffix Parser.externMemberParsers eofByte trees = some marker) :
    ForeignVariadicSuffix productionForeignMemberGrammar eofByte trees marker := by
  unfold foreignVariadicSuffix at h
  split at h
  · rename_i first colon spacing suffix
    cases recognized : foreignVariadicDots suffix with
    | none => simp [recognized, bind, Option.bind] at h
    | some dots =>
      simp only [recognized, bind, Option.bind] at h
      cases parsed : parseForeignParamPattern Parser.externMemberParsers eofByte [first] with
      | error => simp [parsed] at h
      | ok result =>
        obtain ⟨pattern, remaining⟩ := result
        cases remaining with
        | nil =>
          simp only [parsed] at h
          cases h
          exact .named (parseForeignParamPattern_sound parsed) (foreignVariadicDots_sound recognized)
        | cons => simp [parsed] at h
  · exact .unnamed (foreignVariadicDots_sound h)

private theorem foreignVariadicSuffix_complete {eofByte : Nat} {trees : List TokenTree}
    {marker : ForeignVariadic}
    (h : ForeignVariadicSuffix productionForeignMemberGrammar eofByte trees marker) :
    foreignVariadicSuffix Parser.externMemberParsers eofByte trees = some marker := by
  cases h with
  | unnamed dots => cases dots <;> rfl
  | named binder dots =>
    simp [foreignVariadicSuffix, foreignVariadicDots_complete dots,
      parseForeignParamPattern_complete binder, bind, Option.bind, pure]

private theorem foreignVariadicSuffix_none_iff {eofByte : Nat} {trees : List TokenTree} :
    foreignVariadicSuffix Parser.externMemberParsers eofByte trees = none ↔
      ∀ marker, ¬ ForeignVariadicSuffix productionForeignMemberGrammar eofByte trees marker := by
  constructor
  · intro absent marker written
    have recognized := foreignVariadicSuffix_complete written
    rw [absent] at recognized
    contradiction
  · intro absent
    cases recognized : foreignVariadicSuffix Parser.externMemberParsers eofByte trees with
    | none => rfl
    | some marker => exact False.elim (absent marker (foreignVariadicSuffix_sound recognized))

private theorem parseForeignParams_sound {eofByte fuel : Nat} {seen : List String}
    {trees : List TokenTree} {params : List ForeignParam} {marker : Option ForeignVariadic}
    (h : parseForeignParams Parser.externMemberParsers eofByte fuel seen trees = .ok (params, marker)) :
    ForeignParams productionForeignMemberGrammar eofByte fuel seen trees params marker := by
  induction fuel generalizing seen trees params marker with
  | zero =>
    cases trees with
    | nil => cases h; exact .nil
    | cons => contradiction
  | succ fuel ih =>
    cases trees with
    | nil => cases h; exact .nil
    | cons first trees =>
      simp only [parseForeignParams] at h
      cases decorated : ItemSequence.parseOuterAttrs eofByte (first :: trees) with
      | error => simp [decorated, bind, Except.bind] at h
      | ok result =>
        obtain ⟨attrs, input⟩ := result
        simp only [decorated, bind, Except.bind] at h
        cases matched : foreignVariadicSuffix Parser.externMemberParsers eofByte input with
        | some marker =>
          simp only [matched] at h
          cases h
          exact .variadic decorated (foreignVariadicSuffix_sound matched)
        | none =>
          simp only [matched] at h
          have absent := foreignVariadicSuffix_none_iff.mp matched
          cases parsed : parseForeignParam Parser.externMemberParsers eofByte input with
          | error => simp [parsed] at h
          | ok result =>
            obtain ⟨param, afterParam⟩ := result
            simp only [parsed] at h
            cases fresh : addForeignParamName seen param.pattern with
            | error => simp [fresh] at h
            | ok next =>
              simp only [fresh] at h
              split at h
              · cases h
                exact .last decorated absent (parseForeignParam_sound parsed) (addForeignParamName_sound fresh)
              · rename_i span spacing suffix
                cases tail : parseForeignParams Parser.externMemberParsers eofByte fuel next suffix with
                | error => simp [tail] at h
                | ok result =>
                  obtain ⟨params, marker⟩ := result
                  simp only [tail] at h
                  cases h
                  exact .comma decorated absent (parseForeignParam_sound parsed)
                    (addForeignParamName_sound fresh) (ih tail)
              · contradiction

private theorem parseForeignParams_complete {eofByte fuel : Nat} {seen : List String}
    {trees : List TokenTree} {params : List ForeignParam} {marker : Option ForeignVariadic}
    (h : ForeignParams productionForeignMemberGrammar eofByte fuel seen trees params marker) :
    parseForeignParams Parser.externMemberParsers eofByte fuel seen trees = .ok (params, marker) := by
  induction h with
  | nil => simp [parseForeignParams]
  | last decoration absent head fresh =>
    simp only [productionForeignMemberGrammar] at decoration
    simp [parseForeignParams, decoration, foreignVariadicSuffix_none_iff.mpr absent, parseForeignParam_complete head,
      addForeignParamName_complete fresh, bind, Except.bind, pure, Except.pure]
  | comma decoration absent head fresh _ ih =>
    simp only [productionForeignMemberGrammar] at decoration
    simp [parseForeignParams, decoration, foreignVariadicSuffix_none_iff.mpr absent, parseForeignParam_complete head,
      addForeignParamName_complete fresh, ih, bind, Except.bind, pure, Except.pure]
  | variadic decoration suffix =>
    simp only [productionForeignMemberGrammar] at decoration
    simp [parseForeignParams, decoration, foreignVariadicSuffix_complete suffix, bind, Except.bind,
      pure, Except.pure]

private theorem parseForeignReturnType_sound {eofByte : Nat} {trees rest : List TokenTree}
    {returnType : Option (Span × Ty)}
    (h : parseForeignReturnType Parser.externMemberParsers eofByte trees = .ok (returnType, rest)) :
    ForeignReturnTypePrefix productionForeignMemberGrammar eofByte trees returnType rest := by
  unfold parseForeignReturnType at h
  split at h
  · rename_i left right spacing afterArrow
    cases typed : Parser.typePrefix eofByte afterArrow with
    | error => simp [typed, bind, Except.bind] at h
    | ok result =>
      obtain ⟨ty, suffix⟩ := result
      simp only [typed, bind, Except.bind] at h
      cases h
      exact .written typed
  · contradiction
  · rename_i noArrow
    cases h
    exact .omitted (by intro span spacing suffix h; exact noArrow span spacing suffix h)

private theorem parseForeignReturnType_complete {eofByte : Nat} {trees rest : List TokenTree}
    {returnType : Option (Span × Ty)}
    (h : ForeignReturnTypePrefix productionForeignMemberGrammar eofByte trees returnType rest) :
    parseForeignReturnType Parser.externMemberParsers eofByte trees = .ok (returnType, rest) := by
  cases h with
  | omitted noArrow =>
    unfold parseForeignReturnType
    split
    · exact False.elim (noArrow _ _ _ rfl)
    · exact False.elim (noArrow _ _ _ rfl)
    · rfl
  | written typed =>
    simp only [productionForeignMemberGrammar] at typed
    simp [parseForeignReturnType, typed, bind, Except.bind, pure, Except.pure]

private theorem checkForeignVariadicAbi_iff {allowVariadic : Bool} {marker : Option ForeignVariadic} :
    checkForeignVariadicAbi allowVariadic marker = .ok () ↔ marker = none ∨ allowVariadic = true := by
  cases allowVariadic <;> cases marker <;> simp [checkForeignVariadicAbi]

private theorem parseForeignFunction_sound {allowVariadic : Bool} {eofByte : Nat} {keywordSpan semi : Span}
    {trees rest : List TokenTree} {declaration : ForeignDeclaration}
    (h : parseForeignFunction Parser.externMemberParsers allowVariadic eofByte keywordSpan trees = .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar allowVariadic eofByte
      (.leaf keywordSpan (.word "fn") :: trees) declaration semi rest := by
  unfold parseForeignFunction at h
  cases parsed : Parser.identPrefix eofByte trees with
  | error => simp [parsed, bind, Except.bind] at h
  | ok result =>
    obtain ⟨name, afterName⟩ := result
    simp only [parsed, bind, Except.bind] at h
    cases generics : parseForeignLifetimeParamsPrefix eofByte afterName with
    | error => simp [generics] at h
    | ok result =>
      obtain ⟨lifetimeParams, afterGenerics⟩ := result
      simp only [generics] at h
      split at h
      · rename_i openParen closeParen children afterGroup
        cases parameters : parseForeignParams Parser.externMemberParsers closeParen.startByte children.length [] children with
        | error => simp [parameters] at h
        | ok result =>
          obtain ⟨params, marker⟩ := result
          simp only [parameters] at h
          cases accepted : checkForeignVariadicAbi allowVariadic marker with
          | error => simp [accepted] at h
          | ok acceptedUnit =>
            cases acceptedUnit
            simp only [accepted] at h
            cases returned : parseForeignReturnType Parser.externMemberParsers eofByte afterGroup with
            | error => simp [returned] at h
            | ok result =>
              obtain ⟨returnType, afterReturn⟩ := result
              simp only [returned] at h
              cases predicates : parseForeignLifetimeWherePrefix eofByte afterReturn with
              | error => simp [predicates] at h
              | ok result =>
                obtain ⟨lifetimeWhere, afterWhere⟩ := result
                simp only [predicates] at h
                split at h
                · cases h
                  exact .function parsed (parseForeignLifetimeParamsPrefix_iff.mp generics)
                    (parseForeignParams_sound parameters) (checkForeignVariadicAbi_iff.mp accepted)
                    (parseForeignReturnType_sound returned) (parseForeignLifetimeWherePrefix_iff.mp predicates)
                · contradiction
                · contradiction
      · contradiction

private theorem splitForeignStaticMut_sound {trees : List TokenTree} :
    ForeignStaticMutPrefix trees (splitForeignStaticMut trees).1 (splitForeignStaticMut trees).2 := by
  unfold splitForeignStaticMut
  split
  · exact .written
  · rename_i noMut
    exact .omitted (by rintro ⟨span, rest, rfl⟩; exact noMut span rest rfl)

private theorem splitForeignStaticMut_complete {trees rest : List TokenTree} {mutSpan : Option Span}
    (h : ForeignStaticMutPrefix trees mutSpan rest) :
    splitForeignStaticMut trees = (mutSpan, rest) := by
  cases h with
  | written => rfl
  | omitted noMut =>
    unfold splitForeignStaticMut
    split
    · exact False.elim (noMut ⟨_, _, rfl⟩)
    · rfl

private theorem parseForeignStatic_sound {allowVariadic : Bool} {eofByte : Nat} {keywordSpan semi : Span}
    {trees rest : List TokenTree} {declaration : ForeignDeclaration}
    (h : parseForeignStatic Parser.externMemberParsers eofByte keywordSpan trees = .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar allowVariadic eofByte
      (.leaf keywordSpan (.word "static") :: trees) declaration semi rest := by
  unfold parseForeignStatic at h
  have mutability := splitForeignStaticMut_sound (trees := trees)
  cases selected : splitForeignStaticMut trees with
  | mk mutSpan nameInput =>
    simp only [selected] at h mutability
    cases identResult : Parser.identPrefix eofByte nameInput with
    | error => simp [identResult, bind, Except.bind] at h
    | ok result =>
      obtain ⟨name, afterName⟩ := result
      simp only [identResult, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i notJoint
        split at h
        · rename_i colonSpan colonSpacing afterColon
          cases typeResult : Parser.typePrefix eofByte afterColon with
          | error => simp [typeResult] at h
          | ok result =>
            obtain ⟨ty, afterType⟩ := result
            simp only [typeResult] at h
            split at h
            · cases h
              exact .static mutability identResult (noSeparator_iff.mp (by simpa using notJoint))
                typeResult
            · contradiction
        · contradiction

private theorem parseForeignStatic_complete {eofByte : Nat} {keywordSpan colon semi : Span}
    {trees nameInput typeInput rest : List TokenTree} {mutSpan : Option Span} {name : Ident}
    {ty : Ty} {colonSpacing semiSpacing : Spacing}
    (mutability : ForeignStaticMutPrefix trees mutSpan nameInput)
    (identifier : productionForeignMemberGrammar.ident eofByte nameInput name
      (.leaf colon (.punct ':' colonSpacing) :: typeInput))
    (singleColon : ¬ ∃ span suffix,
      SimplePathSeparator (.leaf colon (.punct ':' colonSpacing) :: typeInput) span suffix)
    (type : productionForeignMemberGrammar.ty eofByte typeInput ty
      (.leaf semi (.punct ';' semiSpacing) :: rest)) :
    parseForeignStatic Parser.externMemberParsers eofByte keywordSpan trees = .ok (.static keywordSpan mutSpan name colon ty, semi, rest) := by
  simp only [productionForeignMemberGrammar] at identifier type
  have noJoint := noSeparator_iff.mpr singleColon
  simp [parseForeignStatic, splitForeignStaticMut_complete mutability, identifier, type, noJoint,
    bind, Except.bind, pure, Except.pure]

private theorem parseForeignDeclaration_sound {allowVariadic : Bool} {eofByte : Nat} {trees rest : List TokenTree}
    {declaration : ForeignDeclaration} {semi : Span}
    (h : parseForeignDeclaration Parser.externMemberParsers allowVariadic eofByte trees = .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar allowVariadic eofByte trees declaration semi rest := by
  unfold parseForeignDeclaration at h
  split at h
  · exact parseForeignFunction_sound h
  · exact parseForeignStatic_sound h
  · contradiction

private theorem parseForeignDeclaration_complete {allowVariadic : Bool} {eofByte : Nat} {trees rest : List TokenTree}
    {declaration : ForeignDeclaration} {semi : Span}
    (h : ForeignDeclarationPrefix productionForeignMemberGrammar allowVariadic eofByte trees declaration semi rest) :
    parseForeignDeclaration Parser.externMemberParsers allowVariadic eofByte trees = .ok (declaration, semi, rest) := by
  cases h with
  | function identifier generics parameters abi result predicates =>
    simp only [productionForeignMemberGrammar] at identifier
    simp [parseForeignDeclaration, parseForeignFunction, identifier,
      parseForeignLifetimeParamsPrefix_iff.mpr generics, parseForeignParams_complete parameters,
      checkForeignVariadicAbi_iff.mpr abi, parseForeignReturnType_complete result,
      parseForeignLifetimeWherePrefix_iff.mpr predicates,
      bind, Except.bind, pure, Except.pure]
  | static mutability identifier singleColon type =>
    exact parseForeignStatic_complete mutability identifier singleColon type

private theorem splitForeignSafety_sound {trees : List TokenTree} :
    ∃ tokens, ForeignSafetyTokens tokens (splitForeignSafety trees).1 ∧
      trees = tokens ++ (splitForeignSafety trees).2 := by
  unfold splitForeignSafety
  split
  · exact ⟨_, .safe, rfl⟩
  · exact ⟨_, .«unsafe», rfl⟩
  · exact ⟨[], .omitted, rfl⟩

private theorem splitForeignSafety_complete {allowVariadic : Bool} {eofByte : Nat} {tokens trees rest : List TokenTree}
    {safety : Option ForeignSafety} {declaration : ForeignDeclaration} {semi : Span}
    (h : ForeignSafetyTokens tokens safety)
    (written : ForeignDeclarationPrefix productionForeignMemberGrammar allowVariadic eofByte trees declaration semi rest) :
    splitForeignSafety (tokens ++ trees) = (safety, trees) := by
  cases h with
  | omitted => cases written <;> rfl
  | safe => rfl
  | «unsafe» => rfl

private theorem foreignMacroTerminator_sound {eofByte : Nat} {delimiter : Delimiter}
    {trees rest : List TokenTree} {semi : Option Span}
    (h : foreignMacroTerminator eofByte delimiter trees = .ok (semi, rest)) :
    ForeignMacroTerminator delimiter trees semi rest := by
  unfold foreignMacroTerminator at h
  split at h
  · cases h; exact .brace
  · cases h
    cases delimiter
    · exact .paren
    · contradiction
    · exact .bracket
  · contradiction

private theorem foreignMacroTerminator_complete {eofByte : Nat} {delimiter : Delimiter}
    {trees rest : List TokenTree} {semi : Option Span}
    (h : ForeignMacroTerminator delimiter trees semi rest) :
    foreignMacroTerminator eofByte delimiter trees = .ok (semi, rest) := by
  cases h <;> rfl

private theorem reservedNotSimplePath {spelling : String}
    (notKeyword : spelling ∉ ["crate", "self", "super"]) (unraw : rawIdentText spelling = none)
    (reserved : isRust2024Reserved spelling = true) : ¬ SimplePathWord spelling := by
  intro head
  cases head with
  | keyword member => exact notKeyword member
  | plain _ _ _ unreserved => simp [reserved] at unreserved
  | raw rawWord _ _ _ => simp [unraw] at rawWord

private theorem bareMacroSkipsForeignDeclaration {allowVariadic : Bool} {eofByte : Nat}
    {trees rest : List TokenTree} {invocation : MacroInvocation}
    (h : BareMacroInvocationPrefix trees invocation rest) :
    ∃ diagnostic, parseForeignDeclaration Parser.externMemberParsers allowVariadic eofByte (splitForeignSafety trees).2 =
      .error diagnostic := by
  cases h with
  | invocation writtenPath =>
    cases writtenPath with
    | path root head tail =>
      cases root with
      | rooted separator =>
        cases separator
        exact ⟨_, rfl⟩
      | omitted noSeparator =>
        rename_i spelling _
        by_cases safe : spelling = "safe"
        · subst spelling
          cases tail with
          | stop => exact ⟨_, rfl⟩
          | step separator _ _ =>
            cases separator
            exact ⟨_, rfl⟩
        · have noUnsafe : spelling ≠ "unsafe" := fun eq =>
            reservedNotSimplePath (spelling := "unsafe") (by decide) (by decide) (by decide) (eq ▸ head)
          have noFn : spelling ≠ "fn" := fun eq =>
            reservedNotSimplePath (spelling := "fn") (by decide) (by decide) (by decide) (eq ▸ head)
          have noStatic : spelling ≠ "static" := fun eq =>
            reservedNotSimplePath (spelling := "static") (by decide) (by decide) (by decide) (eq ▸ head)
          exact ⟨_, by
            simp [splitForeignSafety, parseForeignDeclaration, safe, noUnsafe, noFn, noStatic]
            rfl⟩

private theorem parseForeignMember_sound {allowVariadic : Bool} {eofByte : Nat} {trees rest : List TokenTree}
    {item : ForeignMember} (h : parseForeignMember Parser.externMemberParsers allowVariadic eofByte trees = .ok (item, rest)) :
    ForeignMemberPrefix productionForeignMemberGrammar allowVariadic eofByte trees item rest := by
  unfold parseForeignMember at h
  cases attrsResult : ItemSequence.parseOuterAttrs eofByte trees with
  | error => simp [attrsResult, bind, Except.bind] at h
  | ok result =>
    obtain ⟨attrs, afterAttrs⟩ := result
    simp only [attrsResult, bind, Except.bind] at h
    cases visResult : parseVisibilityPrefix afterAttrs with
    | error => simp [visResult] at h
    | ok result =>
      obtain ⟨visibility, input⟩ := result
      simp only [visResult] at h
      have writtenVisibility := parseVisibilityPrefix_sound visResult
      have writtenSafety := splitForeignSafety_sound (trees := input)
      cases selected : splitForeignSafety input with
      | mk safety afterSafety =>
        simp only [selected] at h writtenSafety
        cases declarationResult : parseForeignDeclaration Parser.externMemberParsers allowVariadic eofByte afterSafety with
        | ok result =>
          obtain ⟨declaration, semi, suffix⟩ := result
          simp only [declarationResult] at h
          cases h
          obtain ⟨tokens, qualifier, rfl⟩ := writtenSafety
          exact .declaration (.item attrsResult writtenVisibility qualifier
            (parseForeignDeclaration_sound declarationResult))
        | error diagnostic =>
          simp only [declarationResult] at h
          cases macroResult : parseBareMacroInvocationPrefix eofByte input with
          | error => simp [macroResult] at h
          | ok result =>
            obtain ⟨invocation, afterInvocation⟩ := result
            cases visibility with
            | some _ => simp [macroResult, rejectForeignMacroVisibility] at h
            | none =>
              simp only [macroResult, rejectForeignMacroVisibility] at h
              cases terminatorResult : foreignMacroTerminator eofByte invocation.payload.delimiter afterInvocation with
              | error => simp [terminatorResult] at h
              | ok result =>
                obtain ⟨semi, suffix⟩ := result
                simp only [terminatorResult] at h
                cases h
                cases writtenVisibility with
                | omitted noPub =>
                  exact .macroInvocation attrsResult (.omitted noPub)
                    (parseBareMacroInvocationPrefix_sound macroResult)
                    (foreignMacroTerminator_sound terminatorResult)

private theorem parseForeignMember_complete {allowVariadic : Bool} {eofByte : Nat} {trees rest : List TokenTree}
    {item : ForeignMember} (h : ForeignMemberPrefix productionForeignMemberGrammar allowVariadic eofByte trees item rest) :
    parseForeignMember Parser.externMemberParsers allowVariadic eofByte trees = .ok (item, rest) := by
  cases h with
  | declaration written =>
    cases written with
    | item attributes visibility qualifier written =>
      simp only [productionForeignMemberGrammar] at attributes
      simp [parseForeignMember, attributes, parseVisibilityPrefix_complete visibility,
        splitForeignSafety_complete qualifier written, parseForeignDeclaration_complete written,
        bind, Except.bind, pure, Except.pure]
  | macroInvocation attributes visibility written terminator =>
    simp only [productionForeignMemberGrammar] at attributes
    obtain ⟨diagnostic, failed⟩ := bareMacroSkipsForeignDeclaration (allowVariadic := allowVariadic)
      (eofByte := eofByte) written
    simp only [parseForeignMember, attributes, parseVisibilityPrefix_complete visibility, bind, Except.bind]
    rw [failed, parseBareMacroInvocationPrefix_complete (eofByte := eofByte) written]
    simp [rejectForeignMacroVisibility, foreignMacroTerminator_complete terminator, pure, Except.pure]

private theorem parseForeignMembers_sound {allowVariadic : Bool} {eofByte budget : Nat} {trees : List TokenTree}
    {acc items : List ForeignMember} (h : parseForeignMembers Parser.externMemberParsers allowVariadic eofByte budget trees acc = .ok items) :
    ∃ members, ForeignMembers productionForeignMemberGrammar allowVariadic eofByte budget trees members ∧
      items = acc.reverse ++ members := by
  induction budget generalizing trees acc items with
  | zero =>
    cases trees with
    | nil => cases h; exact ⟨[], .nil, by simp⟩
    | cons => contradiction
  | succ budget ih =>
    cases trees with
    | nil => cases h; exact ⟨[], .nil, by simp⟩
    | cons first trees =>
      simp only [parseForeignMembers] at h
      cases parsed : parseForeignMember Parser.externMemberParsers allowVariadic eofByte (first :: trees) with
      | error => simp [parsed, bind, Except.bind] at h
      | ok result =>
        obtain ⟨item, rest⟩ := result
        simp only [parsed, bind, Except.bind] at h
        obtain ⟨members, tail, rfl⟩ := ih h
        exact ⟨item :: members, .cons (parseForeignMember_sound parsed) tail, by simp⟩

private theorem parseForeignMembers_complete {allowVariadic : Bool} {eofByte budget : Nat} {trees : List TokenTree}
    {items : List ForeignMember}
    (h : ForeignMembers productionForeignMemberGrammar allowVariadic eofByte budget trees items)
    (acc : List ForeignMember) :
    parseForeignMembers Parser.externMemberParsers allowVariadic eofByte budget trees acc = .ok (acc.reverse ++ items) := by
  induction h generalizing acc with
  | nil => simp [parseForeignMembers]
  | cons head _ ih =>
    simp [parseForeignMembers, parseForeignMember_complete head, bind, Except.bind, ih]

private theorem parseExternInnerAttrs_sound {eofByte : Nat} {trees rest : List TokenTree}
    {attrs : List Attribute} (h : parseExternInnerAttrs eofByte trees = .ok (attrs, rest)) :
    ExternInnerAttrs eofByte trees attrs rest := by
  induction trees using parseExternInnerAttrs.induct generalizing attrs rest with
  | case1 hash hashSpacing bang bangSpacing openBracket closeBracket children tail ih =>
    rw [parseExternInnerAttrs] at h
    generalize parsed : parseAttributePrefix eofByte [.leaf hash (.punct '#' hashSpacing),
      .leaf bang (.punct '!' bangSpacing), .group .bracket openBracket closeBracket children] =
      result at h
    rcases result with _ | (_ | ⟨attr, _ | ⟨first, suffix⟩⟩)
    · simp [bind, Except.bind] at h
    · contradiction
    · cases next : parseExternInnerAttrs eofByte tail with
      | error => simp [next, bind, Except.bind] at h
      | ok value =>
        obtain ⟨attrs, rest⟩ := value
        simp only [next, bind, Except.bind, pure, Except.pure] at h
        cases h
        exact .cons parsed (ih next)
    · contradiction
  | case2 _ _ _ _ _ _ =>
    simp [parseExternInnerAttrs] at h
  | case3 trees _ noInner =>
    unfold parseExternInnerAttrs at h
    split at h
    · exact (noInner _ _ _ _ _ rfl).elim
    · exact (noInner _ _ _ _ _ rfl).elim
    · cases h
      exact .stop (by
        rintro ⟨hash, bang, hashSpacing, bangSpacing, rest, eq⟩
        exact noInner hash hashSpacing bang bangSpacing rest eq)

private theorem parseExternInnerAttrs_complete {eofByte : Nat} {trees rest : List TokenTree}
    {attrs : List Attribute} (h : ExternInnerAttrs eofByte trees attrs rest) :
    parseExternInnerAttrs eofByte trees = .ok (attrs, rest) := by
  induction h with
  | cons written _ ih =>
    simp only [parseExternInnerAttrs, written, ih, bind, Except.bind, pure, Except.pure]
  | stop noInner =>
    unfold parseExternInnerAttrs
    split
    · exact (noInner ⟨_, _, _, _, _, rfl⟩).elim
    · exact (noInner ⟨_, _, _, _, _, rfl⟩).elim
    · rfl

theorem parseExternBlockPrefix_sound {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : parseExternBlockPrefix eofByte trees = .ok (block, rest)) :
    ExternBlockPrefix productionForeignMemberGrammar trees block rest := by
  unfold parseExternBlockPrefix parseExternBlockPrefixWith at h
  split at h
  · split at h
    · rename_i externSpan afterExtern
      cases parsedAbi : parseAbi afterExtern with
      | error => simp [parsedAbi, bind, Except.bind] at h
      | ok result =>
        obtain ⟨abi, afterAbi⟩ := result
        simp only [parsedAbi, bind, Except.bind] at h
        split at h
        · rename_i openBrace closeBrace children suffix
          cases parsedAttrs : parseExternInnerAttrs closeBrace.startByte children with
          | error => simp [parsedAttrs] at h
          | ok result =>
            obtain ⟨attrs, members⟩ := result
            simp only [parsedAttrs] at h
            cases parsedBody : parseForeignMembers Parser.externMemberParsers (supportsForeignVariadicAbi abi)
                closeBrace.startByte members.length members [] with
            | error => simp [parsedBody] at h
            | ok items =>
              simp only [parsedBody] at h
              cases h
              obtain ⟨tokens, writtenAbi, rfl⟩ := parseAbi_sound parsedAbi
              obtain ⟨items, body, rfl⟩ := parseForeignMembers_sound parsedBody
              exact .block writtenAbi supportsForeignVariadicAbi_iff
                (parseExternInnerAttrs_sound parsedAttrs) body
        · contradiction
    · contradiction
  · contradiction

theorem parseExternBlockPrefix_complete {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : ExternBlockPrefix productionForeignMemberGrammar trees block rest) :
    parseExternBlockPrefix eofByte trees = .ok (block, rest) := by
  cases h with
  | block writtenAbi eligibility innerAttrs body =>
    have allowed := Bool.eq_iff_iff.mpr (supportsForeignVariadicAbi_iff.trans eligibility.symm)
    simp [parseExternBlockPrefix, parseExternBlockPrefixWith, parseAbi_complete writtenAbi, allowed,
      parseExternInnerAttrs_complete innerAttrs, parseForeignMembers_complete body [],
      bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
