module

public import Silmaril.Languages.Rust.Grammar.Attribute
public import Silmaril.Languages.Rust.Grammar.ExternBlock
public import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs
public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.Parser

/-! # Rust 2024 extern blocks in grouped source

The [pinned Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md)
describes external blocks and their declarations. These rules describe the
production parser's fragment, starting with grouped siblings. The lexer
supplies literal validity and the distinction between raw and unraw words.
-/

namespace Silmaril.Languages.Rust.Grammar

/-- Zero or one ABI token, retaining its exact spelling and span. For a lexed
string, the closing quote (or final raw delimiter hash) rules out a suffix. -/
public inductive ExternAbiTokens : List TokenTree → Option ExternAbi → Prop where
  | omitted : ExternAbiTokens [] none
  | ordinary {span : Span} {spelling : String} (quote : spelling.back = '"') :
      ExternAbiTokens [.leaf span (.literal .string spelling)] (some ⟨span, spelling⟩)
  | raw {span : Span} {spelling : String} (ending : spelling.back = '"' ∨ spelling.back = '#') :
      ExternAbiTokens [.leaf span (.literal .rawString spelling)] (some ⟨span, spelling⟩)

/-- The shared productions used within a foreign member. Each relation carries
its region's EOF, exact result and remaining siblings. -/
public structure ForeignMemberGrammar where
  outerAttrs : Nat → List TokenTree → List Attribute → List TokenTree → Prop
  ident : Nat → List TokenTree → Ident → List TokenTree → Prop
  ty : Nat → List TokenTree → Ty → List TokenTree → Prop

/-- Interpret the shared productions through their current parsers. Their
internal syntax, budgets and successful consumption are opaque to this grammar. -/
public def productionForeignMemberGrammar : ForeignMemberGrammar where
  outerAttrs eof trees attrs rest := ItemSequence.parseOuterAttrs eof trees = .ok (attrs, rest)
  ident eof trees name rest := Parser.identPrefix eof trees = .ok (name, rest)
  ty eof trees ty rest := Parser.typePrefix eof trees = .ok (ty, rest)

/-- A member may spell one unraw safety qualifier. The declaration starts
with an unraw `fn` or `static`, so omission cannot skip a qualifier. -/
public inductive ForeignSafetyTokens : List TokenTree → Option ForeignSafety → Prop where
  | omitted : ForeignSafetyTokens [] none
  | safe {span : Span} : ForeignSafetyTokens [.leaf span (.word "safe")] (some (.safe span))
  | «unsafe» {span : Span} :
      ForeignSafetyTokens [.leaf span (.word "unsafe")] (some (.«unsafe» span))

/-- The optional, unraw `mut` before a foreign static's name. -/
public inductive ForeignStaticMutPrefix : List TokenTree → Option Span → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noMut : ¬ ∃ span rest, trees = .leaf span (.word "mut") :: rest) :
      ForeignStaticMutPrefix trees none trees
  | written {span : Span} {rest : List TokenTree} :
      ForeignStaticMutPrefix (.leaf span (.word "mut") :: rest) (some span) rest

/-- An exact underscore leaf or a named parameter from the shared identifier
production. Unraw `mut` cannot start a parameter in this profile. -/
public inductive ForeignParamPatternPrefix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → ForeignParamPattern → List TokenTree → Prop where
  | wildcard {span : Span} {rest : List TokenTree} :
      ForeignParamPatternPrefix shared eofByte (.leaf span (.word "_") :: rest) (.wildcard span) rest
  | named {span : Span} {spelling : String} {trees rest : List TokenTree} {name : Ident}
      (notWildcard : spelling ≠ "_") (notMut : spelling ≠ "mut")
      (identifier : shared.ident eofByte (.leaf span (.word spelling) :: trees) name rest) :
      ForeignParamPatternPrefix shared eofByte (.leaf span (.word spelling) :: trees) (.named name) rest

/-- The undecorated parameter core consumes its pattern, single colon and type.
The surrounding list supplies outer attributes and any following comma. -/
public inductive ForeignParamPrefix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → ForeignParam → List TokenTree → Prop where
  | param {trees typeInput rest : List TokenTree} {pattern : ForeignParamPattern}
      {colon : Span} {spacing : Spacing} {ty : Ty}
      (written : ForeignParamPatternPrefix shared eofByte trees pattern
        (.leaf colon (.punct ':' spacing) :: typeInput))
      (singleColon : ¬ ∃ span suffix,
        SimplePathSeparator (.leaf colon (.punct ':' spacing) :: typeInput) span suffix)
      (type : shared.ty eofByte typeInput ty rest) :
      ForeignParamPrefix shared eofByte trees
        ⟨⟨pattern.span.startByte, ty.span.endByte⟩, pattern, colon, ty, none, []⟩ rest

/-- Track distinct identifier texts throughout a signature. An underscore
does not introduce a name and can be repeated. -/
public inductive ForeignParamNames : List String → ForeignParamPattern → List String → Prop where
  | wildcard {seen : List String} {span : Span} : ForeignParamNames seen (.wildcard span) seen
  | named {seen : List String} {name : Ident} (fresh : name.text ∉ seen) :
      ForeignParamNames seen (.named name) (name.text :: seen)

/-- Three written dots and an optional trailing comma. The first two dots
must be joint. The final dot can be joint to the comma. -/
public inductive ForeignVariadicDots : List TokenTree → ForeignVariadic → Prop where
  | marker {first second third : Span} {thirdSpacing : Spacing} :
      ForeignVariadicDots
        [.leaf first (.punct '.' .joint), .leaf second (.punct '.' .joint),
          .leaf third (.punct '.' thirdSpacing)] ⟨first, second, third, none, none, []⟩
  | trailingComma {first second third comma : Span} {thirdSpacing commaSpacing : Spacing} :
      ForeignVariadicDots
        [.leaf first (.punct '.' .joint), .leaf second (.punct '.' .joint),
          .leaf third (.punct '.' thirdSpacing), .leaf comma (.punct ',' commaSpacing)]
        ⟨first, second, third, some comma, none, []⟩

/-- The variadic suffix after any outer attributes. A binder is a single
identifier or wildcard token followed by its colon. -/
public inductive ForeignVariadicSuffix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → ForeignVariadic → Prop where
  | unnamed {trees : List TokenTree} {marker : ForeignVariadic}
      (dots : ForeignVariadicDots trees marker) :
      ForeignVariadicSuffix shared eofByte trees marker
  | named {first : TokenTree} {colon : Span} {spacing : Spacing} {trees : List TokenTree}
      {pattern : ForeignParamPattern} {marker : ForeignVariadic}
      (binder : ForeignParamPatternPrefix shared eofByte [first] pattern [])
      (dots : ForeignVariadicDots trees marker) :
      ForeignVariadicSuffix shared eofByte (first :: .leaf colon (.punct ':' spacing) :: trees)
        {marker with binder := some ⟨pattern, colon⟩}

/-- Consume all parameter-group children in order. Each nonempty slot takes
its outer attribute prefix before the fixed parameter or terminal marker.
The caller supplies the closing parenthesis's start as EOF. A comma followed
by the empty rule is nonvariadic. -/
public inductive ForeignParams (shared : ForeignMemberGrammar) (eofByte : Nat) :
    Nat → List String → List TokenTree → List ForeignParam → Option ForeignVariadic → Prop where
  | nil {budget : Nat} {seen : List String} : ForeignParams shared eofByte budget seen [] [] none
  | last {budget : Nat} {seen next : List String} {first : TokenTree} {trees input : List TokenTree}
      {attrs : List Attribute} {param : ForeignParam}
      (decoration : shared.outerAttrs eofByte (first :: trees) attrs input)
      (noMarker : ∀ marker, ¬ ForeignVariadicSuffix shared eofByte input marker)
      (head : ForeignParamPrefix shared eofByte input param [])
      (fresh : ForeignParamNames seen param.pattern next) :
      ForeignParams shared eofByte (budget + 1) seen (first :: trees)
        [{param with outerAttrs := attrs}] none
  | comma {budget : Nat} {seen next : List String} {first : TokenTree}
      {trees input rest : List TokenTree} {attrs : List Attribute}
      {param : ForeignParam} {params : List ForeignParam}
      {commaSpan : Span} {spacing : Spacing} {variadic : Option ForeignVariadic}
      (decoration : shared.outerAttrs eofByte (first :: trees) attrs input)
      (noMarker : ∀ marker, ¬ ForeignVariadicSuffix shared eofByte input marker)
      (head : ForeignParamPrefix shared eofByte input param
        (.leaf commaSpan (.punct ',' spacing) :: rest))
      (fresh : ForeignParamNames seen param.pattern next)
      (tail : ForeignParams shared eofByte budget next rest params variadic) :
      ForeignParams shared eofByte (budget + 1) seen (first :: trees)
        ({param with outerAttrs := attrs, commaSpan := some commaSpan} :: params) variadic
  | variadic {budget : Nat} {seen : List String} {first : TokenTree}
      {trees input : List TokenTree} {attrs : List Attribute} {marker : ForeignVariadic}
      (decoration : shared.outerAttrs eofByte (first :: trees) attrs input)
      (suffix : ForeignVariadicSuffix shared eofByte input marker) :
      ForeignParams shared eofByte (budget + 1) seen (first :: trees)
        [] (some {marker with outerAttrs := attrs})

/-- Optional return type, with the full span of a joint arrow. A leading
hyphen commits to a written return type. -/
public inductive ForeignReturnTypePrefix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → Option (Span × Ty) → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noArrow : ∀ span spacing rest, trees ≠ .leaf span (.punct '-' spacing) :: rest) :
      ForeignReturnTypePrefix shared eofByte trees none trees
  | written {left right : Span} {spacing : Spacing} {trees rest : List TokenTree} {ty : Ty}
      (type : shared.ty eofByte trees ty rest) :
      ForeignReturnTypePrefix shared eofByte
        (.leaf left (.punct '-' .joint) :: .leaf right (.punct '>' spacing) :: trees)
        (some (⟨left.startByte, right.endByte⟩, ty)) rest

/-- An unraw declaration keyword, followed by the function or static syntax.
Functions place lifetime parameters before the parameter group and lifetime
predicates after the optional return type. Both declarations end in a semicolon. -/
public inductive ForeignDeclarationPrefix (shared : ForeignMemberGrammar)
    (allowVariadic : Bool) (eofByte : Nat) :
    List TokenTree → ForeignDeclaration → Span → List TokenTree → Prop where
  | function {keywordSpan openParen closeParen semi : Span} {spacing : Spacing}
      {trees afterName children afterGroup afterResult rest : List TokenTree} {name : Ident}
      {params : List ForeignParam} {returnType : Option (Span × Ty)}
      {variadic : Option ForeignVariadic}
      {lifetimeParams : Option ForeignLifetimeParams} {lifetimeWhere : Option ForeignLifetimeWhere}
      (identifier : shared.ident eofByte trees name afterName)
      (generics : ForeignLifetimeParamsPrefix shared.outerAttrs eofByte afterName lifetimeParams
        (.group .paren openParen closeParen children :: afterGroup))
      (parameters : ForeignParams shared closeParen.startByte children.length [] children params variadic)
      (abi : variadic = none ∨ allowVariadic = true)
      (result : ForeignReturnTypePrefix shared eofByte afterGroup returnType afterResult)
      (predicates : ForeignLifetimeWherePrefix afterResult lifetimeWhere
        (.leaf semi (.punct ';' spacing) :: rest)) :
      ForeignDeclarationPrefix shared allowVariadic eofByte (.leaf keywordSpan (.word "fn") :: trees)
        (.function ⟨keywordSpan, name, openParen, closeParen, params, returnType, variadic,
          lifetimeParams, lifetimeWhere⟩) semi rest
  | static {keywordSpan colon semi : Span} {mutSpan : Option Span}
      {trees nameInput typeInput rest : List TokenTree} {name : Ident} {ty : Ty}
      {colonSpacing semiSpacing : Spacing}
      (mutability : ForeignStaticMutPrefix trees mutSpan nameInput)
      (identifier : shared.ident eofByte nameInput name (.leaf colon (.punct ':' colonSpacing) :: typeInput))
      (singleColon : ¬ ∃ span suffix,
        SimplePathSeparator (.leaf colon (.punct ':' colonSpacing) :: typeInput) span suffix)
      (type : shared.ty eofByte typeInput ty (.leaf semi (.punct ';' semiSpacing) :: rest)) :
      ForeignDeclarationPrefix shared allowVariadic eofByte (.leaf keywordSpan (.word "static") :: trees)
        (.static keywordSpan mutSpan name colon ty) semi rest

/-- A member with its exact AST and suffix. The shared visibility relation
consumes the optional prefix between the outer attributes and safety qualifier.
The member span starts at the safety qualifier or declaration keyword. -/
public inductive ForeignItemPrefix (shared : ForeignMemberGrammar) (allowVariadic : Bool) (eofByte : Nat) :
    List TokenTree → ForeignItem → List TokenTree → Prop where
  | item {trees afterAttrs qualifier declarationInput rest : List TokenTree} {attrs : List Attribute}
      {visibility : Option Visibility} {safety : Option ForeignSafety}
      {declaration : ForeignDeclaration} {semi : Span}
      (attributes : shared.outerAttrs eofByte trees attrs afterAttrs)
      (visibilitySyntax : VisibilityPrefix afterAttrs visibility (qualifier ++ declarationInput))
      (qualifierSyntax : ForeignSafetyTokens qualifier safety)
      (written : ForeignDeclarationPrefix shared allowVariadic eofByte declarationInput declaration semi rest) :
      ForeignItemPrefix shared allowVariadic eofByte trees
        ⟨⟨(qualifier ++ declarationInput).head?.elim eofByte (·.span.startByte), semi.endByte⟩,
          attrs, safety, declaration, semi, visibility⟩ rest

/-- Parenthesis and bracket invocations consume a semicolon. A brace
invocation consumes no terminator and leaves its original suffix verbatim. -/
public inductive ForeignMacroTerminator : Delimiter → List TokenTree → Option Span → List TokenTree → Prop where
  | brace {rest : List TokenTree} : ForeignMacroTerminator .brace rest none rest
  | paren {semi : Span} {spacing : Spacing} {rest : List TokenTree} :
      ForeignMacroTerminator .paren (.leaf semi (.punct ';' spacing) :: rest) (some semi) rest
  | bracket {semi : Span} {spacing : Spacing} {rest : List TokenTree} :
      ForeignMacroTerminator .bracket (.leaf semi (.punct ';' spacing) :: rest) (some semi) rest

/-- A declaration or a macro invocation with outer attributes. The macro
branch requires absent visibility and a bare path, bang and group. -/
public inductive ForeignMemberPrefix (shared : ForeignMemberGrammar) (allowVariadic : Bool) (eofByte : Nat) :
    List TokenTree → ForeignMember → List TokenTree → Prop where
  | declaration {trees rest : List TokenTree} {item : ForeignItem}
      (written : ForeignItemPrefix shared allowVariadic eofByte trees item rest) :
      ForeignMemberPrefix shared allowVariadic eofByte trees (.declaration item) rest
  | macroInvocation {trees input afterInvocation rest : List TokenTree} {attrs : List Attribute}
      {invocation : MacroInvocation} {semi : Option Span}
      (attributes : shared.outerAttrs eofByte trees attrs input)
      (noVisibility : VisibilityPrefix input none input)
      (written : BareMacroInvocationPrefix input invocation afterInvocation)
      (terminator : ForeignMacroTerminator invocation.payload.delimiter afterInvocation semi rest) :
      ForeignMemberPrefix shared allowVariadic eofByte trees (.macroInvocation ⟨attrs, invocation, semi⟩) rest

/-- All brace children are consumed in member order. The bound counts member
steps and is initially the number of child siblings. This includes the actual
loop's success on empty input at budget zero, without a decrease assumption
on the shared productions. -/
public inductive ForeignMembers (shared : ForeignMemberGrammar) (allowVariadic : Bool) (eofByte : Nat) :
    Nat → List TokenTree → List ForeignMember → Prop where
  | nil {budget : Nat} : ForeignMembers shared allowVariadic eofByte budget [] []
  | cons {budget : Nat} {first : TokenTree} {trees rest : List TokenTree}
      {item : ForeignMember} {items : List ForeignMember}
      (head : ForeignMemberPrefix shared allowVariadic eofByte (first :: trees) item rest)
      (tail : ForeignMembers shared allowVariadic eofByte budget rest items) :
      ForeignMembers shared allowVariadic eofByte (budget + 1) (first :: trees) (item :: items)

/-- The maximal leading sequence of inner attributes. A written attribute
consumes exactly a `#` leaf, a `!` leaf and a bracket group. The shared
attribute parser supplies the exact carrier for those three trees. -/
public inductive ExternInnerAttrs (eofByte : Nat) :
    List TokenTree → List Attribute → List TokenTree → Prop where
  | stop {trees : List TokenTree}
      (noInner : ¬ ∃ hash bang hashSpacing bangSpacing rest,
        trees = .leaf hash (.punct '#' hashSpacing) :: .leaf bang (.punct '!' bangSpacing) :: rest) :
      ExternInnerAttrs eofByte trees [] trees
  | cons {hash bang openBracket closeBracket : Span} {hashSpacing bangSpacing : Spacing}
      {children trees rest : List TokenTree} {attr : Attribute} {attrs : List Attribute}
      (written : parseAttributePrefix eofByte [.leaf hash (.punct '#' hashSpacing),
        .leaf bang (.punct '!' bangSpacing), .group .bracket openBracket closeBracket children] =
        .ok (some (attr, [])))
      (tail : ExternInnerAttrs eofByte trees attrs rest) :
      ExternInnerAttrs eofByte
        (.leaf hash (.punct '#' hashSpacing) :: .leaf bang (.punct '!' bangSpacing) ::
          .group .bracket openBracket closeBracket children :: trees) (attr :: attrs) rest

/-- Exactly `unsafe extern [ABI] { INNER_ATTRS MEMBERS }` at the front of a sibling list.
The block uses the closing brace's start as child EOF, preserves the written
header and brace spans, and leaves following siblings untouched. -/
public inductive ExternBlockPrefix (shared : ForeignMemberGrammar) :
    List TokenTree → ExternBlock → List TokenTree → Prop where
  | block {unsafeSpan externSpan openBrace closeBrace : Span} {abi : Option ExternAbi}
      {allowVariadic : Bool}
      {abiTokens children members rest : List TokenTree} {items : List ForeignMember}
      {attrs : List Attribute}
      (writtenAbi : ExternAbiTokens abiTokens abi)
      (eligibility : allowVariadic = true ↔ ExternAbiVariadic abi)
      (innerAttrs : ExternInnerAttrs closeBrace.startByte children attrs members)
      (body : ForeignMembers shared allowVariadic closeBrace.startByte members.length members items) :
      ExternBlockPrefix shared
        (.leaf unsafeSpan (.word "unsafe") :: .leaf externSpan (.word "extern") ::
          (abiTokens ++ .group .brace openBrace closeBrace children :: rest))
        ⟨⟨unsafeSpan.startByte, closeBrace.endByte⟩, unsafeSpan, externSpan, abi,
          openBrace, closeBrace, items, attrs⟩ rest

end Silmaril.Languages.Rust.Grammar
