module

public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Items

namespace Silmaril.Languages.Rust.Grammar

private theorem initial_iff {eofByte : Nat} {trees : List TokenTree} :
    checkInitialImplQualification eofByte trees = .ok () ↔
      ¬ ∃ span spacing tail, trees = .leaf span (.punct '<' spacing) :: tail ∧
        ∃ path rest, parseQualifiedPathPrefix .ty eofByte trees = .ok (path, rest) := by
  unfold checkInitialImplQualification
  split
  · split
    · split <;> simp_all [throwThe, throw, bind, Except.bind]
    · rename_i h
      constructor
      · rintro _ ⟨_, _, _, _, path, rest, he⟩
        exact h path rest he
      · intro _; rfl
  · rename_i h
    exact ⟨fun _ ⟨s, sp, ts, hts, _⟩ => h s sp ts hts, fun _ => rfl⟩

private theorem target_iff {eofByte : Nat} {first self : Ty}
    {start trees selfStart rest : List TokenTree} {traitRef : Option ImplTrait} :
    parseImplTarget eofByte first start trees = .ok (traitRef, self, selfStart, rest) ↔
      ImplTargetPrefix (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        first start trees traitRef self selfStart rest := by
  constructor
  · intro h
    unfold parseImplTarget at h
    split at h
    · rename_i span afterFor
      cases ht : parseTyPrefix eofByte afterFor with
      | error => simp [ht, bind, Except.bind] at h
      | ok out =>
        obtain ⟨target, suffix⟩ := out
        simp only [ht, bind, Except.bind, pure, Except.pure] at h
        cases h
        exact .positive ht
    · rename_i absent
      cases h
      exact .inherent absent
  · intro h
    cases h with
    | inherent absent => unfold parseImplTarget; split <;> first | rfl | exact False.elim (absent _ _ rfl)
    | positive ht => simp [parseImplTarget, ht, bind, Except.bind, pure, Except.pure]

private theorem pathArgs_iff (t : Ty) : hasImplPathArguments t = true ↔ WrittenImplArgs t := by
  cases t <;> simp [hasImplPathArguments, WrittenImplArgs, List.any_eq_true, or_assoc]

private theorem plain_iff (t : Ty) : requirePlainImplPath t = .ok () ↔ PlainImplType t := by
  cases t <;> simp [requirePlainImplPath, PlainImplType, ← pathArgs_iff, throw, pure, Except.pure]

private theorem identRun_forward {names : List PathName} (h : ImplIdentifierRun names) :
    names ≠ [] ∧ names.all isImplIdentifier = true := by
  induction h with
  | last => simp [isImplIdentifier]
  | next _ ih => simp [isImplIdentifier, ih.2]

private theorem identRun_reverse {names : List PathName} (nonempty : names ≠ [])
    (allNames : names.all isImplIdentifier = true) : ImplIdentifierRun names := by
  induction names with
  | nil => contradiction
  | cons first rest ih =>
    cases first with
    | ident name =>
      cases rest with
      | nil => exact .last
      | cons head tail => exact .next (ih (by simp) (by simpa [isImplIdentifier] using allNames))
    | keyword => simp [isImplIdentifier] at allNames

private theorem identRun_iff (names : List PathName) : implIdentifierRun names = true ↔ ImplIdentifierRun names := by
  cases names with
  | nil => exact ⟨by simp [implIdentifierRun], fun h => by cases h⟩
  | cons head rest =>
    constructor
    · intro h
      exact identRun_reverse (by simp) (by simpa [implIdentifierRun] using h)
    · intro h
      simpa [implIdentifierRun] using (identRun_forward h).2

private theorem parentRun_iff (names : List PathName) : implParentRun names = true ↔ ImplParentRun names := by
  constructor
  · induction names with
    | nil => simp [implParentRun, implIdentifierRun]
    | cons first rest ih =>
      cases first with
      | ident name => exact fun h => .names ((identRun_iff _).mp h)
      | keyword span k =>
        cases k <;> simp [implParentRun, implIdentifierRun, isImplIdentifier]
        exact fun h => .parent (ih h)
  · intro h
    induction h with
    | parent _ ih => exact ih
    | names h =>
      cases h with
      | last => rfl
      | next tail => exact (identRun_iff _).mpr (.next tail)

private theorem rootedNames_iff (root : Option Span) (names : List PathName) :
    rootedImplNames root names = true ↔ RootedImplNames root names := by
  constructor
  · intro h
    unfold rootedImplNames at h
    split at h
    · exact .absolute ((identRun_iff _).mp h)
    · exact .cratePath ((identRun_iff _).mp h)
    · exact .selfPath ((parentRun_iff _).mp h)
    · exact .superPath ((parentRun_iff _).mp h)
    · contradiction
  · intro h
    cases h with
    | absolute d | cratePath d => exact (identRun_iff _).mpr d
    | selfPath d | superPath d => exact (parentRun_iff _).mpr d

private theorem selectedPlain_iff (t : Ty) : requireSelectedPlainImplType t = .ok () ↔ SelectedPlainImplType t := by
  cases t <;> simp only [requireSelectedPlainImplType, SelectedPlainImplType, RootedImplType]
  all_goals try rw [plain_iff, or_false]
  simp [PlainImplType, rootedNames_iff, List.all_eq_true, throw, and_assoc]

private theorem refTarget_iff (ty : Ty) : checkImplRefTarget ty = .ok () ↔ ImplRefTarget ty := by
  cases ty
  case ref span lifetime mutability pointee =>
    rw [checkImplRefTarget, refTarget_iff pointee]
    exact ⟨.reference, fun h => by
      cases h with
      | reference h => exact h
      | path h => simp [SelectedPlainImplType, PlainImplType, RootedImplType] at h⟩
  all_goals
    rw [checkImplRefTarget, selectedPlain_iff] <;> try (intro _ _ _ _ h; cases h)
    exact ⟨.path, fun h => by cases h; assumption⟩
termination_by structural ty

private theorem referenceSelf_iff (tr : Option ImplTrait) (ty : Ty) :
    requireReferencePlainSelf tr ty = .ok () ↔ ReferencePlainSelf tr ty := by
  cases tr <;> cases ty <;> simp only [requireReferencePlainSelf, ReferencePlainSelf] <;>
    first | exact selectedPlain_iff _ | exact refTarget_iff _

private theorem extended_iff (check : Ty → Except Diagnostic Unit)
    (checkSelf : Option ImplTrait → Ty → Except Diagnostic Unit) (traitRef : Option ImplTrait) (self : Ty) :
    checkImplTypes check checkSelf true traitRef self = .ok () ↔
      ExtendedImplType self ∧ (∀ tr, traitRef = some tr → ExtendedImplType tr.path) := by
  cases traitRef with
  | none => cases self <;> simp [checkImplTypes, isUnqualifiedImplPath, ExtendedImplType,
      bind, Except.bind, pure, Except.pure]
  | some tr =>
    obtain ⟨path, _⟩ := tr
    cases path <;> cases self <;> simp [checkImplTypes, isUnqualifiedImplPath, ExtendedImplType,
      throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

private theorem plainTypes_iff {check : Ty → Except Diagnostic Unit} {plain : Ty → Prop}
    {checkSelf : Option ImplTrait → Ty → Except Diagnostic Unit} {plainSelf : Option ImplTrait → Ty → Prop}
    (spec : ∀ ty, check ty = .ok () ↔ plain ty) (specSelf : ∀ tr ty, checkSelf tr ty = .ok () ↔ plainSelf tr ty)
    (traitRef : Option ImplTrait) (self : Ty) :
    checkImplTypes check checkSelf false traitRef self = .ok () ↔
      plainSelf traitRef self ∧ (∀ tr, traitRef = some tr → plain tr.path) := by
  cases traitRef with
  | none => simpa [checkImplTypes] using specSelf none self
  | some tr =>
    cases ht : check tr.path with
    | error => simp [checkImplTypes, bind, Except.bind, ht, ← spec]
    | ok v => cases v; simp [checkImplTypes, bind, Except.bind, ht, ← spec, specSelf]

private theorem branch_iff {check : Ty → Except Diagnostic Unit} {plain : Ty → Prop}
    {checkSelf : Option ImplTrait → Ty → Except Diagnostic Unit} {plainSelf : Option ImplTrait → Ty → Prop}
    (spec : ∀ ty, check ty = .ok () ↔ plain ty) (specSelf : ∀ tr ty, checkSelf tr ty = .ok () ↔ plainSelf tr ty)
    (generics : Option GenericParams) (clause : Option WhereClause)
    (first self : Ty) (traitRef : Option ImplTrait) (kind : ImplHeadKind) :
    (let clauses := generics.isSome || clause.isSome
     let args := hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self)
     checkImplTypes check checkSelf (clauses || args) traitRef self = .ok () ∧
       (if clauses then .generic else if args then .parameterized else .plain) = kind) ↔
      ImplHeadBranchAt plain plainSelf generics clause first self traitRef kind := by
  have hc : (generics.isSome || clause.isSome) = true ↔ ImplHasClauses generics clause := by
    cases generics <;> cases clause <;> simp [ImplHasClauses]
  have ha : (hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self)) = true ↔
      WrittenImplArgs first ∨ (traitRef ≠ none ∧ WrittenImplArgs self) := by
    cases traitRef <;> simp [pathArgs_iff]
  dsimp only
  cases cg : (generics.isSome || clause.isSome) <;>
    cases ca : (hasImplPathArguments first || (traitRef.isSome && hasImplPathArguments self))
  all_goals
    constructor
    · rintro ⟨hv, rfl⟩
      first
      | exact .plain (by simpa [cg] using hc.symm) (by simpa [ca] using ha.symm)
          (plainTypes_iff spec specSelf _ _ |>.mp hv).1 (plainTypes_iff spec specSelf _ _ |>.mp hv).2
      | exact .parameterized (by simpa [cg] using hc.symm) (ha.mp ca)
          (extended_iff _ _ _ _ |>.mp hv).1 (extended_iff _ _ _ _ |>.mp hv).2
      | exact .generic (hc.mp cg) (extended_iff _ _ _ _ |>.mp hv).1 (extended_iff _ _ _ _ |>.mp hv).2
    · intro h
      cases h with
      | generic hw hs ht => simp_all [extended_iff]
      | parameterized hn hw hs ht => simp_all [extended_iff]
      | plain hn hw hs ht => simp_all [plainTypes_iff spec specSelf]

private theorem implHeadAt_iff {check : Ty → Except Diagnostic Unit} {plain : Ty → Prop}
    {checkSelf : Option ImplTrait → Ty → Except Diagnostic Unit} {plainSelf : Option ImplTrait → Ty → Prop}
    (spec : ∀ ty, check ty = .ok () ↔ plain ty) (specSelf : ∀ tr ty, checkSelf tr ty = .ok () ↔ plainSelf tr ty)
    {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseImplHeadAt check checkSelf eofByte trees = .ok (head, body) ↔
      ImplHeadPrefixAt plain plainSelf (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body := by
  constructor
  · intro h
    simp only [parseImplHeadAt, bind, Except.bind, pure, Except.pure] at h
    cases hq : checkInitialImplQualification eofByte trees with
    | error => simp [hq] at h
    | ok v =>
      cases v
      simp only [hq] at h
      cases hg : parseGenericParamsPrefix eofByte trees with
      | error => simp [hg] at h
      | ok g =>
        obtain ⟨generics, firstStart⟩ := g
        simp only [hg] at h
        cases ht : parseTyPrefix eofByte firstStart with
        | error => simp [ht] at h
        | ok t =>
          obtain ⟨first, afterFirst⟩ := t
          simp only [ht] at h
          cases hs : parseImplTarget eofByte first firstStart afterFirst with
          | error => simp [hs] at h
          | ok u =>
            obtain ⟨tr, self, selfStart, afterTarget⟩ := u
            simp only [hs] at h
            cases hw : parseWhereClausePrefix eofByte afterTarget with
            | error => simp [hw] at h
            | ok w =>
              obtain ⟨clause, suffix⟩ := w
              simp only [hw] at h
              cases hv : checkImplTypes check checkSelf ((generics.isSome || clause.isSome) ||
                  (hasImplPathArguments first || (tr.isSome && hasImplPathArguments self))) tr self with
              | error => simp [hv] at h
              | ok v =>
                cases v
                simp only [hv] at h
                cases h
                exact .written (initial_iff.mp hq) hg ht (target_iff.mp hs) hw
                  ((branch_iff spec specSelf ..).mp ⟨hv, rfl⟩)
  · intro h
    cases h with
    | written hq hg ht hs hw hb =>
      obtain ⟨hv, hk⟩ := (branch_iff spec specSelf ..).mpr hb
      simp only [parseImplHeadAt, bind, Except.bind, pure, Except.pure, initial_iff.mpr hq,
        hg, ht, target_iff.mpr hs, hw, hv, hk]

public theorem Proofs.parseImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefix (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  implHeadAt_iff plain_iff (fun _ => plain_iff)

public theorem Proofs.parseRootedImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefixWith SelectedPlainImplType
        (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  implHeadAt_iff selectedPlain_iff (fun _ => selectedPlain_iff)

public theorem Proofs.parseReferenceImplHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead} :
    parseReferenceImplHeadPrefix eofByte trees = .ok (head, body) ↔
      ImplHeadPrefixAt SelectedPlainImplType ReferencePlainSelf
        (fun ts => ∃ p tail, parseQualifiedPathPrefix .ty eofByte ts = .ok (p, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts t tail => parseTyPrefix eofByte ts = .ok (t, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body :=
  implHeadAt_iff selectedPlain_iff referenceSelf_iff

public theorem Proofs.rootedImplHead_of_legacy {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) := by
  apply Proofs.parseRootedImplHeadPrefix_iff.mpr
  cases Proofs.parseImplHeadPrefix_iff.mp h with
  | written hq hg ht hs hw hb =>
    refine .written hq hg ht hs hw ?_
    cases hb with
    | generic hg self tr => exact .generic hg self tr
    | parameterized hg args self tr => exact .parameterized hg args self tr
    | plain hg args self tr => exact .plain hg args (.inl self) (fun p hp => .inl (tr p hp))

public theorem Proofs.legacyImplHead_of_rooted_nonplain {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseRootedImplHeadPrefix eofByte trees = .ok (head, body)) (nonplain : head.kind ≠ .plain) :
    parseImplHeadPrefix eofByte trees = .ok (head, body) := by
  apply Proofs.parseImplHeadPrefix_iff.mpr
  cases Proofs.parseRootedImplHeadPrefix_iff.mp h with
  | written hq hg ht hs hw hb =>
    refine .written hq hg ht hs hw ?_
    cases hb with
    | generic hg self tr => exact .generic hg self tr
    | parameterized hg args self tr => exact .parameterized hg args self tr
    | plain => exact False.elim (nonplain rfl)

private theorem referencePlainSelf_of_selected (tr : Option ImplTrait) (ty : Ty)
    (h : SelectedPlainImplType ty) : ReferencePlainSelf tr ty := by
  cases tr <;> cases ty <;> first | exact h |
    (simp [SelectedPlainImplType, PlainImplType, RootedImplType] at h)

public theorem Proofs.referenceImplHead_of_rooted {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseRootedImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseReferenceImplHeadPrefix eofByte trees = .ok (head, body) := by
  apply Proofs.parseReferenceImplHeadPrefix_iff.mpr
  cases Proofs.parseRootedImplHeadPrefix_iff.mp h with
  | written hq hg ht hs hw hb =>
    refine .written hq hg ht hs hw ?_
    cases hb with
    | generic hg self tr => exact .generic hg self tr
    | parameterized hg args self tr => exact .parameterized hg args self tr
    | plain hg args self tr => exact .plain hg args (referencePlainSelf_of_selected _ _ self) tr

private theorem referencePlainSelf_cases (tr : Option ImplTrait) (ty : Ty) (h : ReferencePlainSelf tr ty) :
    SelectedPlainImplType ty ∨ ∃ trait span lifetime mutability pointee,
      tr = some trait ∧ ty = .ref span lifetime mutability pointee ∧ ImplRefTarget pointee := by
  cases tr <;> cases ty <;> first | exact .inl h | exact .inr ⟨_, _, _, _, _, rfl, rfl, h⟩

public theorem Proofs.referenceImplHead_new_shape {eofByte : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseReferenceImplHeadPrefix eofByte trees = .ok (head, body)) :
    parseRootedImplHeadPrefix eofByte trees = .ok (head, body) ∨
      ∃ tr span lifetime mutability pointee, head.kind = .plain ∧ head.traitRef = some tr ∧
        head.selfTy = .ref span lifetime mutability pointee ∧ ImplRefTarget pointee := by
  cases Proofs.parseReferenceImplHeadPrefix_iff.mp h with
  | written hq hg ht hs hw hb =>
    cases hb with
    | generic clauses self tr =>
      exact .inl (Proofs.parseRootedImplHeadPrefix_iff.mpr (.written hq hg ht hs hw (.generic clauses self tr)))
    | parameterized clauses args self tr =>
      exact .inl (Proofs.parseRootedImplHeadPrefix_iff.mpr (.written hq hg ht hs hw (.parameterized clauses args self tr)))
    | plain clauses args self tr =>
      rcases referencePlainSelf_cases _ _ self with plain | ⟨tr, sp, lt, mutability, p, hm, he, hp⟩
      · exact .inl (Proofs.parseRootedImplHeadPrefix_iff.mpr (.written hq hg ht hs hw (.plain clauses args plain tr)))
      · exact .inr ⟨tr, sp, lt, mutability, p, rfl, hm, he, hp⟩

private theorem orderedImplAt_plain
    (parseHead : Nat → List TokenTree → Except Diagnostic (ImplHead × List TokenTree))
    {eofByte : Nat} {input headInput bodyInput : List TokenTree}
    {decoration : ItemDecoration} {keyword : Span} {head : ImplHead}
    (decorate : parseItemDecorationPrefix eofByte input = .ok (decoration, .leaf keyword (.word "impl") :: headInput))
    (readHead : parseHead eofByte headInput = .ok (head, bodyInput))
    (plain : head.kind = .plain) :
    parseOrderedAssociatedItemUsing parseHead eofByte input =
      (parseOrderedAssociatedBodyPrefix head.mode eofByte bodyInput).map fun (body, rest) =>
        let item := Item.implItem ⟨⟨keyword.startByte, body.closeBrace.endByte⟩,
          keyword, head.traitRef, head.selfTy, body.functionsOnly⟩
        (⟨decoration, ⟨item, body.members⟩⟩, rest) := by
  obtain ⟨generics, start, tr, self, selfStart, clause, kind⟩ := head
  cases plain
  cases h : parseOrderedAssociatedBodyPrefix
    (ImplHead.mode ⟨generics, start, tr, self, selfStart, clause, .plain⟩) eofByte bodyInput <;>
    simp [parseOrderedAssociatedItemUsing, decorate, parseImplUsing,
      readHead, orderedAssociatedBody, h, bind, Except.bind, pure, Except.pure, Except.map]
  rfl

public theorem Proofs.rootedOrderedImpl_plain {eofByte : Nat} {input headInput bodyInput : List TokenTree}
    {decoration : ItemDecoration} {keyword : Span} {head : ImplHead}
    (decorate : parseItemDecorationPrefix eofByte input = .ok (decoration, .leaf keyword (.word "impl") :: headInput))
    (readHead : parseRootedImplHeadPrefix eofByte headInput = .ok (head, bodyInput))
    (plain : head.kind = .plain) :
    parseRootedOrderedAssociatedItemPrefix eofByte input =
      (parseOrderedAssociatedBodyPrefix head.mode eofByte bodyInput).map fun (body, rest) =>
        let item := Item.implItem ⟨⟨keyword.startByte, body.closeBrace.endByte⟩,
          keyword, head.traitRef, head.selfTy, body.functionsOnly⟩
        (⟨decoration, ⟨item, body.members⟩⟩, rest) :=
  orderedImplAt_plain parseRootedImplHeadPrefix decorate readHead plain

public theorem Proofs.referenceOrderedImpl_plain {eofByte : Nat} {input headInput bodyInput : List TokenTree}
    {decoration : ItemDecoration} {keyword : Span} {head : ImplHead}
    (decorate : parseItemDecorationPrefix eofByte input = .ok (decoration, .leaf keyword (.word "impl") :: headInput))
    (readHead : parseReferenceImplHeadPrefix eofByte headInput = .ok (head, bodyInput))
    (plain : head.kind = .plain) :
    parseReferenceOrderedAssociatedItemPrefix eofByte input =
      (parseOrderedAssociatedBodyPrefix head.mode eofByte bodyInput).map fun (body, rest) =>
        let item := Item.implItem ⟨⟨keyword.startByte, body.closeBrace.endByte⟩,
          keyword, head.traitRef, head.selfTy, body.functionsOnly⟩
        (⟨decoration, ⟨item, body.members⟩⟩, rest) :=
  orderedImplAt_plain parseReferenceImplHeadPrefix decorate readHead plain

public theorem Proofs.parseTraitHeadPrefix_iff {eofByte : Nat} {trees body : List TokenTree} {head : TraitHead} :
    parseTraitHeadPrefix eofByte trees = .ok (head, body) ↔
      TraitHeadPrefix (fun ts n tail => parseIdentPrefix eofByte ts = .ok (n, tail))
        (fun ts g tail => parseGenericParamsPrefix eofByte ts = .ok (g, tail))
        (fun ts w tail => parseWhereClausePrefix eofByte ts = .ok (w, tail)) trees head body := by
  constructor
  · intro h
    simp only [parseTraitHeadPrefix, bind, Except.bind, pure, Except.pure] at h
    cases hn : parseIdentPrefix eofByte trees with
    | error => simp [hn] at h
    | ok n =>
      obtain ⟨name, afterName⟩ := n
      simp only [hn] at h
      cases hg : parseGenericParamsPrefix eofByte afterName with
      | error => simp [hg] at h
      | ok g =>
        obtain ⟨generics, afterParams⟩ := g
        simp only [hg] at h
        cases hw : parseWhereClausePrefix eofByte afterParams with
        | error => simp [hw] at h
        | ok w =>
          obtain ⟨clause, suffix⟩ := w
          simp only [hw] at h
          cases h
          exact .written hn hg hw
  · rintro ⟨hn, hg, hw⟩
    simp only [parseTraitHeadPrefix, bind, Except.bind, pure, Except.pure, hn, hg, hw]

public theorem Proofs.implHead_for_commit {eofByte : Nat} {input firstStart afterFor : List TokenTree}
    {first : Ty} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp tail, input = .leaf s (.punct '<' sp) :: tail ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, .leaf span (.word "for") :: afterFor))
    (missingTarget : parseTyPrefix eofByte afterFor = .error d) :
    parseImplHeadPrefix eofByte input = .error d ∧ parseRootedImplHeadPrefix eofByte input = .error d ∧
      parseReferenceImplHeadPrefix eofByte input = .error d := by
  simp [parseImplHeadPrefix, parseRootedImplHeadPrefix, parseReferenceImplHeadPrefix, parseImplHeadAt,
    initial_iff.mpr precheck, params, firstType, parseImplTarget, missingTarget,
    bind, Except.bind]

public theorem Proofs.implHead_where_commit {eofByte : Nat} {input firstStart afterFirst selfStart tail : List TokenTree}
    {first self : Ty} {generics : Option GenericParams} {tr : Option ImplTrait} {span : Span} {d : Diagnostic}
    (precheck : ¬ ∃ s sp ts, input = .leaf s (.punct '<' sp) :: ts ∧
      ∃ p rest, parseQualifiedPathPrefix .ty eofByte input = .ok (p, rest))
    (params : parseGenericParamsPrefix eofByte input = .ok (generics, firstStart))
    (firstType : parseTyPrefix eofByte firstStart = .ok (first, afterFirst))
    (target : ImplTargetPrefix (fun ts t r => parseTyPrefix eofByte ts = .ok (t, r))
      first firstStart afterFirst tr self selfStart (.leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseImplHeadPrefix eofByte input = .error d ∧ parseRootedImplHeadPrefix eofByte input = .error d ∧
      parseReferenceImplHeadPrefix eofByte input = .error d := by
  simp [parseImplHeadPrefix, parseRootedImplHeadPrefix, parseReferenceImplHeadPrefix, parseImplHeadAt,
    initial_iff.mpr precheck, params, firstType, target_iff.mpr target, malformed,
    bind, Except.bind]

public theorem Proofs.traitHead_where_commit {eofByte : Nat} {input afterName tail : List TokenTree}
    {name : Ident} {generics : Option GenericParams} {span : Span} {d : Diagnostic}
    (nameRead : parseIdentPrefix eofByte input = .ok (name, afterName))
    (params : parseGenericParamsPrefix eofByte afterName = .ok (generics, .leaf span (.word "where") :: tail))
    (malformed : parseWhereClausePrefix eofByte (.leaf span (.word "where") :: tail) = .error d) :
    parseTraitHeadPrefix eofByte input = .error d := by
  simp [parseTraitHeadPrefix, nameRead, params, malformed, bind, Except.bind]

end Silmaril.Languages.Rust.Grammar
