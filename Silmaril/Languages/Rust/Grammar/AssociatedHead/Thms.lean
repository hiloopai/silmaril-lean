module

public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
import Silmaril.Proofs.Languages.Rust.Grammar.AssociatedHead

namespace Silmaril.Languages.Rust.Grammar

/-- Independent pre-body partition over exact type/parameter/where delegates
at the original EOF, using their existing source-sized budgets. The result
is the original body input, not necessarily a valid brace body. -/
public theorem parseImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefix (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseImplHeadPrefix_iff

/-- The same partition with the selected plain-path gate. Type AST spans and
original pre-body suffix still come from the shared delegates at original EOF. -/
public theorem parseRootedImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefixWith SelectedPlainImplType
        (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseRootedImplHeadPrefix_iff

/-- Exact selected reference-head partition: the trait-position contract is
still `SelectedPlainImplType`; only positive plain self position changes. -/
public theorem parseReferenceImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseReferenceImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefixAt SelectedPlainImplType ReferencePlainSelf
        (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseReferenceImplHeadPrefix_iff

/-- The new profile preserves every rooted-profile success, including kind,
mode, exact AST, and suffix. -/
public theorem referenceImplHead_of_rooted {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseRootedImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseReferenceImplHeadPrefix eofByte trees = .ok (head, body) :=
  Proofs.referenceImplHead_of_rooted h

/-- Any new success has a positive trait reference and a plain reference self
whose pointee is in the checked chain. No other branch gains an admission. -/
public theorem referenceImplHead_new_shape {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseReferenceImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) ∨
      ∃ tr span lifetime mutability pointee, head.kind = .plain ∧ head.traitRef = some tr ∧
        head.selfTy = .ref span lifetime mutability pointee ∧ ImplRefTarget pointee :=
  Proofs.referenceImplHead_new_shape h

/-- No previous successful head changes its AST, branch, mode or suffix. -/
public theorem rootedImplHead_of_legacy {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) :=
  Proofs.rootedImplHead_of_legacy h

/-- No additional generic or parameterized heads are admitted. -/
public theorem legacyImplHead_of_rooted_nonplain {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseRootedImplHeadPrefix eofByte trees = .ok (head, body)) (nonplain : head.kind ≠ .plain) :
    parseImplHeadPrefix eofByte trees = .ok (head, body) :=
  Proofs.legacyImplHead_of_rooted_nonplain h nonplain

/-- For the plain branch, compose the checked head with the existing ordered
body at its selected mode. Member order, brace spans, child EOF and suffix
are then given by `parseOrderedAssociatedBodyPrefix_iff`. -/
public theorem rootedOrderedImpl_plain {eofByte : Nat} {input headInput bodyInput : List TokenTree}
    {decoration : ItemDecoration} {keyword : Span} {head : ImplHead}
    (decorate : parseItemDecorationPrefix eofByte input = .ok (decoration, .leaf keyword (.word "impl") :: headInput))
    (readHead : parseRootedImplHeadPrefix eofByte headInput = .ok (head, bodyInput))
    (plain : head.kind = .plain) :
    parseRootedOrderedAssociatedItemPrefix eofByte input =
      (parseOrderedAssociatedBodyPrefix head.mode eofByte bodyInput).map fun (body, rest) =>
        let item := Item.implItem ⟨⟨keyword.startByte, body.closeBrace.endByte⟩,
          keyword, head.traitRef, head.selfTy, body.functionsOnly⟩
        (⟨decoration, ⟨item, body.members⟩⟩, rest) :=
  Proofs.rootedOrderedImpl_plain decorate readHead plain

/-- The existing ordered body, at the mode and exact body start selected by
an independently derived plain reference-profile head. -/
public theorem referenceOrderedImpl_plain {eofByte : Nat} {input headInput bodyInput : List TokenTree}
    {decoration : ItemDecoration} {keyword : Span} {head : ImplHead}
    (decorate : parseItemDecorationPrefix eofByte input = .ok (decoration, .leaf keyword (.word "impl") :: headInput))
    (readHead : parseReferenceImplHeadPrefix eofByte headInput = .ok (head, bodyInput))
    (plain : head.kind = .plain) :
    parseReferenceOrderedAssociatedItemPrefix eofByte input =
      (parseOrderedAssociatedBodyPrefix head.mode eofByte bodyInput).map fun (body, rest) =>
        let item := Item.implItem ⟨⟨keyword.startByte, body.closeBrace.endByte⟩,
          keyword, head.traitRef, head.selfTy, body.functionsOnly⟩
        (⟨decoration, ⟨item, body.members⟩⟩, rest) :=
  Proofs.referenceOrderedImpl_plain decorate readHead plain

/-- The trait declaration arm uses the same delegate scopes and leaves the
exact body input. Written clauses select the existing generic trait carrier. -/
public theorem parseTraitHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : TraitHead} :
    parseTraitHeadPrefix eofByte trees = .ok (head, body) ↔
      TraitHeadPrefix (fun ts n tail => parseIdentPrefix eofByte ts = .ok (n, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  Proofs.parseTraitHeadPrefix_iff

/-- An unraw `for` commits even when its target does not parse. -/
public theorem implHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_for_commit precheck params firstType missingTarget).1

/-- Opting in does not retry a malformed committed `for` target. -/
public theorem rootedImplHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseRootedImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_for_commit precheck params firstType missingTarget).2.1

/-- The reference profile cannot retry a malformed committed `for` target. -/
public theorem referenceImplHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseReferenceImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_for_commit precheck params firstType missingTarget).2.2

/-- Failure of a written `where` is propagated before type-profile admission
or body parsing, in either impl arm. -/
public theorem implHead_where_commit {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_where_commit precheck params firstType target malformed).1

/-- Opting in does not retry a malformed committed `where`. -/
public theorem rootedImplHead_where_commit
    {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseRootedImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_where_commit precheck params firstType target malformed).2.1

/-- The reference profile cannot retry a malformed committed `where`. -/
public theorem referenceImplHead_where_commit
    {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseReferenceImplHeadPrefix eofByte input = .error d :=
  (Proofs.implHead_where_commit precheck params firstType target malformed).2.2

/-- Trait definitions likewise propagate a failed written `where`. -/
public theorem traitHead_where_commit {eofByte : Nat} {input afterName tail : List TokenTree}
    {name : Ident} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (nameRead : parseIdentPrefix eofByte input = .ok (name, afterName))
    (params : parseGenericParamsPrefix eofByte afterName = .ok (generics, .leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseTraitHeadPrefix eofByte input = .error d :=
  Proofs.traitHead_where_commit nameRead params malformed

end Silmaril.Languages.Rust.Grammar
