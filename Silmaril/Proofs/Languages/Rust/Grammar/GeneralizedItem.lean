module

import all Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ItemSequence
public import Silmaril.Languages.Rust.Grammar.GeneralizedItem.Defs
import Silmaril.Languages.Rust.Grammar.ModuleBody.Thms
import Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Thms
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Grammar.AssociatedHead.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Defs

namespace Silmaril.Languages.Rust.Grammar

private theorem entries_iff {α : Type} {scope : String} {eofByte fuel : Nat}
    {entry : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {trees : List TokenTree} {innerRev outerRev : List Attribute}
    {itemsRev : List α}
    {outAttrs : List Attribute} {outItems : List α} :
    ItemSequence.contents scope eofByte entry
      fuel trees innerRev outerRev itemsRev = .ok (outAttrs, outItems) ↔
      ∃ attrs items, ItemEntries (fun ts result => parseAttributePrefix eofByte ts = .ok result)
        (fun attrs ts item rest => entry attrs ts = .ok (item, rest)) fuel itemsRev.isEmpty outerRev.reverse trees attrs items ∧
        outAttrs = innerRev.reverse ++ attrs ∧ outItems = itemsRev.reverse ++ items := by
  induction fuel generalizing trees innerRev outerRev itemsRev outAttrs outItems with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨_, _, h, _, _⟩; cases h
  | succ fuel ih =>
    constructor
    · intro h
      simp only [ItemSequence.contents, bind, Except.bind, pure, Except.pure] at h
      cases ha : parseAttributePrefix eofByte trees with
      | error => simp [ha] at h
      | ok r =>
        cases r with
        | some pair =>
          obtain ⟨a, next⟩ := pair
          simp only [ha] at h
          cases hs : a.style with
          | inner bang =>
            cases outerRev <;> cases itemsRev <;> simp only [hs, List.isEmpty, Bool.and, ite_true, Bool.false_eq_true, ite_false] at h
            · obtain ⟨attrs, items, tail, rfl, rfl⟩ := ih.mp h
              exact ⟨a :: attrs, outItems, .inner ha hs tail, by simp [List.append_assoc], by simp⟩
            all_goals contradiction
          | outer =>
            simp only [hs] at h
            obtain ⟨attrs, items, tail, rfl, rfl⟩ := ih.mp h
            exact ⟨attrs, items, .outer ha hs (by simpa using tail), rfl, rfl⟩
        | none =>
          simp only [ha] at h
          by_cases hd : (trees.isEmpty && outerRev.isEmpty) = true
          · simp at hd
            obtain ⟨rfl, rfl⟩ := hd
            cases h
            exact ⟨[], [], .done ha, by simp, by simp⟩
          · simp only [hd] at h
            cases hm : entry outerRev.reverse trees with
            | error => simp [hm] at h
            | ok r =>
              obtain ⟨value, next⟩ := r
              simp only [hm] at h
              obtain ⟨attrs, items, tail, rfl, rfl⟩ := ih.mp h
              have notDone : trees ≠ [] ∨ outerRev.reverse ≠ [] := by
                by_cases ht : trees = []
                · exact .inr (fun ho => hd (by simpa [ht] using ho))
                · exact .inl ht
              exact ⟨attrs, value :: items, .member notDone ha
                hm tail, rfl, by simp [List.append_assoc]⟩
    · rintro ⟨attrs, items, h, rfl, rfl⟩
      generalize ho : outerRev.reverse = pending at h
      generalize hl : itemsRev.isEmpty = leading at h
      cases h with
      | done ha =>
        have : outerRev = [] := by simpa using ho
        subst outerRev
        simp [ItemSequence.contents, ha, bind, Except.bind, pure, Except.pure]
      | @inner _ _ next a _ attrs items ha hs tail =>
        have : outerRev = [] := by simpa using ho
        subst outerRev
        have : itemsRev = [] := by simpa using hl
        subst itemsRev
        have h := (ih (trees := next) (innerRev := a :: innerRev) (outerRev := []) (itemsRev := [])
          (outAttrs := innerRev.reverse ++ a :: attrs) (outItems := items)).mpr
          ⟨attrs, items, tail, by simp [List.append_assoc], by simp⟩
        simpa [ItemSequence.contents, ha, hs, bind, Except.bind, pure, Except.pure] using h
      | outer ha hs tail =>
        have h := (ih (outerRev := _ :: outerRev) (innerRev := innerRev) (itemsRev := itemsRev)).mpr
          ⟨_, _, by simpa [ho, hl] using tail, rfl, rfl⟩
        simpa [ItemSequence.contents, ha, hs, bind, Except.bind] using h
      | @member _ _ _ attrs _ next value items notDone ha hm tail =>
        have hd : ¬ (trees.isEmpty && outerRev.isEmpty) = true := by
          intro h
          simp at h
          exact notDone.elim (fun hn => hn h.1) (fun hn => hn (by simp [← ho, h.2]))
        have h := (ih (trees := next) (innerRev := innerRev) (outerRev := []) (itemsRev := value :: itemsRev)
          (outAttrs := innerRev.reverse ++ attrs) (outItems := itemsRev.reverse ++ value :: items)).mpr
          ⟨attrs, items, tail, rfl, by simp [List.append_assoc]⟩
        simpa [ItemSequence.contents, ha, hd, ho, hm, bind, Except.bind] using h

private theorem entries_congr {α : Type} {attr : List TokenTree → Option (Attribute × List TokenTree) → Prop}
    {entry entry' : List Attribute → List TokenTree → α → List TokenTree → Prop}
    {n : Nat} {leading : Bool} {pending attrs : List Attribute} {trees : List TokenTree} {items : List α}
    (h : ItemEntries attr entry n leading pending trees attrs items)
    (step : ∀ a ts i tail, entry a ts i tail → entry' a ts i tail) :
    ItemEntries attr entry' n leading pending trees attrs items := by
  induction h with
  | done ha => exact .done ha
  | inner ha hs _ ih => exact .inner ha hs ih
  | outer ha hs _ ih => exact .outer ha hs ih
  | member hold ha hm _ ih => exact .member hold ha (step _ _ _ _ hm) ih

private theorem sequence_iff {α : Type} {scope : String} {eof : Nat} {trees : List TokenTree}
    {entry : Nat → List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {Entry : Nat → List Attribute → List TokenTree → α → List TokenTree → Prop}
    {attrs : List Attribute} {items : List α}
    (step : ∀ e a ts i s, entry e a ts = .ok (i, s) ↔ Entry e a ts i s) :
    ItemSequence.contents scope eof (entry eof) (trees.length + 1) trees [] [] [] = .ok (attrs, items) ↔
      ItemContents Entry eof trees attrs items := by
  rw [entries_iff]
  simp only [List.isEmpty_nil, List.reverse_nil, List.nil_append]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => entries_congr h (fun _ _ _ _ h => (step ..).mp h),
    fun h => ⟨_, _, entries_congr h (fun _ _ _ _ h => (step ..).mpr h), rfl, rfl⟩⟩

private theorem body_iff {eof : Nat} {vis : Option Visibility} {input suffix : List TokenTree}
    {item : GeneralizedItem}
    {read : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated GeneralizedItem))}
    {Contents : Nat → List TokenTree → List Attribute → List (Decorated GeneralizedItem) → Prop}
    (spec : ∀ e t a i, read e t = .ok (a, i) ↔ Contents e t a i) :
    parseGeneralizedItemBody eof read vis input = .ok (item, suffix) ↔
      GeneralizedBodyPrefix Contents eof vis input item suffix := by
  constructor
  · intro h
    cases hh : splitItemHead input with
    | ordinary =>
      cases hp : parseOrdinaryItem eof vis input with
      | error => simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
      | ok v =>
        rcases v with ⟨i, r⟩
        simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
        rcases h with ⟨rfl, rfl⟩
        exact .ordinary hh hp
    | traitItem keyword tail =>
      cases hp : parseTraitWith orderedAssociatedBody eof keyword tail with
      | error => simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
      | ok v =>
        rcases v with ⟨⟨i, m⟩, r⟩
        simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
        rcases h with ⟨rfl, rfl⟩
        exact .traitItem hh (show OrderedTraitTail _ _ _ ⟨i, m⟩ _ from hp)
    | implItem keyword tail =>
      cases hp : parseImplUsing parseReferenceImplHeadPrefix orderedAssociatedBody eof keyword tail with
      | error => simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
      | ok v =>
        rcases v with ⟨⟨i, m⟩, r⟩
        simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
        rcases h with ⟨rfl, rfl⟩
        exact .implItem hh (show OrderedImplTail _ _ _ ⟨i, m⟩ _ from hp)
    | freeTypeAlias keyword tail =>
      cases hp : parseFreeTypeAliasTail eof keyword tail with
      | error => simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
      | ok v =>
        rcases v with ⟨i, r⟩
        simp [parseGeneralizedItemBody, hh, hp, Except.map] at h
        rcases h with ⟨rfl, rfl⟩
        exact .freeTypeAlias hh (parseFreeTypeAliasTail_iff.mp hp)
    | moduleItem keyword tail =>
      simp only [parseGeneralizedItemBody, hh, parseModule, Except.map, bind, Except.bind, pure, Except.pure] at h
      cases hi : parseIdentPrefix eof tail with
      | error => simp [hi] at h
      | ok v =>
        rcases v with ⟨name, afterName⟩
        cases hb : parseModuleBodyPrefix eof read afterName with
        | error => simp [hi, hb] at h
        | ok v =>
          rcases v with ⟨body, rest⟩
          simp [hi, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .moduleItem hh hi ((parseModuleBodyPrefix_iff spec).mp hb)
  · intro h
    cases h with
    | ordinary hh hp => simp [parseGeneralizedItemBody, hh, OrdinaryItemPrefix] at hp ⊢; simp [hp, Except.map]
    | traitItem hh hp =>
      simp only [OrderedTraitTail] at hp
      simp [parseGeneralizedItemBody, hh, hp, Except.map]
    | implItem hh hp =>
      simp only [OrderedImplTail] at hp
      simp [parseGeneralizedItemBody, hh, hp, Except.map]
    | freeTypeAlias hh hp =>
      simp [parseGeneralizedItemBody, hh, parseFreeTypeAliasTail_iff.mpr hp, Except.map]
    | moduleItem hh hi hb =>
      simp [parseGeneralizedItemBody, hh, parseModule, hi, (parseModuleBodyPrefix_iff spec).mpr hb,
        bind, Except.bind, pure, Except.pure, Except.map]

private theorem entry_iff (fuel : Nat) (eof : Nat) (attrs : List Attribute) (trees : List TokenTree)
    (item : Decorated GeneralizedItem) (suffix : List TokenTree) :
    parseGeneralizedDecoratedItem eof fuel attrs trees = .ok (item, suffix) ↔
      GeneralizedEntry fuel eof attrs trees item suffix := by
  induction fuel generalizing eof attrs trees item suffix with
  | zero => simp [GeneralizedEntry, parseGeneralizedDecoratedItem]
  | succ fuel ih =>
    have spec : ∀ e t a i, ItemSequence.parseModule e t (parseGeneralizedDecoratedItem e fuel) = .ok (a, i) ↔
        ItemContents (GeneralizedEntry fuel) e t a i := fun _ _ _ _ => sequence_iff ih
    rcases item with ⟨⟨outer, vis⟩, item⟩
    simp only [GeneralizedEntry, parseGeneralizedDecoratedItem, decorate, bind, Except.bind, pure, Except.pure]
    cases hv : parseVisibilityPrefix trees with
    | error => simp
    | ok v =>
      rcases v with ⟨visibility, input⟩
      constructor
      · intro h
        cases hb : parseGeneralizedItemBody eof
            (fun e t => ItemSequence.parseModule e t (parseGeneralizedDecoratedItem e fuel)) visibility input with
        | error => simp [hb] at h
        | ok v =>
          rcases v with ⟨i, r⟩
          simp [hb] at h
          rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          exact ⟨_, rfl, rfl, (body_iff spec).mp hb⟩
      · rintro ⟨_, h, rfl, hb⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [(body_iff spec).mpr hb]

public theorem Proofs.parseGeneralizedItemPrefixWithFuel_iff {fuel eof : Nat} {trees suffix : List TokenTree}
    {item : Decorated GeneralizedItem} :
    parseGeneralizedItemPrefixWithFuel fuel eof trees = .ok (item, suffix) ↔
      ∃ attrs input, ItemSequence.parseOuterAttrs eof trees = .ok (attrs, input) ∧
        GeneralizedEntry fuel eof attrs input item suffix := by
  cases h : ItemSequence.parseOuterAttrs eof trees with
  | error => simp [parseGeneralizedItemPrefixWithFuel, h, bind, Except.bind]
  | ok v =>
    rcases v with ⟨attrs, input⟩
    simp [parseGeneralizedItemPrefixWithFuel, h, bind, Except.bind, entry_iff, and_assoc]

public theorem Proofs.parseGeneralizedItemFileTrees_iff {eof : Nat} {trees : List TokenTree}
    {file : GeneralizedItemFile} :
    parseGeneralizedItemFileTrees eof trees = .ok file ↔ GeneralizedFileSyntax eof trees file := by
  rcases file with ⟨span, attrs, items⟩
  have hs : ItemSequence.parse eof trees (parseGeneralizedDecoratedItem eof (itemBudget eof)) = .ok (attrs, items) ↔
      ItemContents (GeneralizedEntry (eof + 1)) eof trees attrs items := sequence_iff (entry_iff _)
  rw [GeneralizedFileSyntax, ← hs]
  cases h : ItemSequence.parse eof trees (parseGeneralizedDecoratedItem eof (itemBudget eof)) with
  | error => simp [parseGeneralizedItemFileTrees, h, bind, Except.bind]
  | ok v =>
    rcases v with ⟨a, is⟩
    simp [parseGeneralizedItemFileTrees, h, bind, Except.bind, pure, Except.pure, eq_comm]

private theorem entries_lift {α β : Type} {attr : List TokenTree → Option (Attribute × List TokenTree) → Prop}
    {entry : List Attribute → List TokenTree → α → List TokenTree → Prop}
    {entry' : List Attribute → List TokenTree → β → List TokenTree → Prop} {project : β → Option α}
    {n : Nat} {leading : Bool} {pending attrs : List Attribute} {trees : List TokenTree} {items : List α}
    (h : ItemEntries attr entry n leading pending trees attrs items)
    (step : ∀ a ts i tail, entry a ts i tail → ∃ j, entry' a ts j tail ∧ project j = some i) :
    ∃ items', ItemEntries attr entry' n leading pending trees attrs items' ∧ items'.mapM project = some items := by
  induction h with
  | done ha => exact ⟨[], .done ha, rfl⟩
  | inner ha hs _ ih => obtain ⟨_, h, p⟩ := ih; exact ⟨_, .inner ha hs h, p⟩
  | outer ha hs _ ih => obtain ⟨_, h, p⟩ := ih; exact ⟨_, .outer ha hs h, p⟩
  | member hold ha hm _ ih =>
    obtain ⟨j, hj, hp⟩ := step _ _ _ _ hm
    obtain ⟨js, h, ps⟩ := ih
    exact ⟨j :: js, .member hold ha hj h, by simp [hp, ps]⟩

private theorem sequence_lift {α β : Type} {scope : String} {eof : Nat} {trees : List TokenTree}
    {entry : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {entry' : List Attribute → List TokenTree → Except Diagnostic (β × List TokenTree)}
    {attrs : List Attribute} {items : List α} {project : β → Option α}
    (h : ItemSequence.contents scope eof entry (trees.length + 1) trees [] [] [] = .ok (attrs, items))
    (step : ∀ a ts i tail, entry a ts = .ok (i, tail) →
      ∃ j, entry' a ts = .ok (j, tail) ∧ project j = some i) :
    ∃ items', ItemSequence.contents scope eof entry' (trees.length + 1) trees [] [] [] = .ok (attrs, items') ∧
      items'.mapM project = some items := by
  obtain ⟨_, _, h, rfl, rfl⟩ := entries_iff.mp h
  obtain ⟨items', hj, hp⟩ := entries_lift h step
  exact ⟨items', entries_iff.mpr ⟨_, _, hj, rfl, rfl⟩, hp⟩

private def memberProjection (item : Decorated AssociatedItem) : Option (Decorated AssociatedFn) :=
  match item.value with
  | .function fn => some ⟨item.decoration, fn⟩
  | _ => none

private theorem fnStartsWithKeyword {eof : Nat} {allow : Bool} {input rest : List TokenTree} {f : AssociatedFn}
    (h : parseAssociatedFnPrefix eof allow input = .ok (f, rest)) :
    ∃ s ts, input = .leaf s (.word "fn") :: ts := by
  simp only [parseAssociatedFnPrefix, Parser.associatedFunctionPrefix, Parser.parseFnHeader,
    bind, Except.bind] at h
  obtain _ | ⟨head, tail⟩ := input
  · simp [Parser.word, Parser.require] at h
  cases head with
  | group => simp [Parser.word, Parser.require] at h
  | leaf s head =>
    cases head <;> simp [Parser.word, Parser.require] at h
    case word spelling =>
      by_cases eq : spelling = "fn"
      · exact ⟨s, tail, by simp [eq]⟩
      · simp [eq] at h

private theorem member_lift {mode : AssociatedItemMode} {eof : Nat} {outer : List Attribute}
    {trees rest : List TokenTree} {f : Decorated AssociatedFn}
    (h : parseLegacyAssociatedMember (mode == .traitDecl) eof outer trees = .ok (f, rest)) :
    ∃ j, parseAssociatedMemberPrefix mode eof outer trees = .ok (j, rest) ∧ memberProjection j = some f := by
  simp only [parseLegacyAssociatedMember, bind, Except.bind, pure, Except.pure] at h
  cases hd : decorate outer trees with
  | error => simp [hd] at h
  | ok p =>
    rcases p with ⟨decoration, input⟩
    cases hf : parseAssociatedFnPrefix eof (mode == .traitDecl) input with
    | error => simp [hd, hf] at h
    | ok v =>
      rcases v with ⟨fn, tail⟩
      simp [hd, hf] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨s, ts, rfl⟩ := fnStartsWithKeyword hf
      exact ⟨⟨decoration, .function fn⟩, by simp [parseAssociatedMemberPrefix, hd, hf,
        bind, Except.bind, pure, Except.pure], rfl⟩

private theorem memberProjection_all {members : List (Decorated AssociatedItem)} {fns : List (Decorated AssociatedFn)}
    (h : members.mapM memberProjection = some fns) :
    allFunctions members = true ∧ members.filterMap memberProjection = fns := by
  unfold allFunctions
  induction members generalizing fns with
  | nil => simp at h; simp [← h]
  | cons m ms ih =>
    rcases m with ⟨decoration, m⟩
    cases m <;> simp [memberProjection, bind, Option.bind] at h
    case function fn =>
      cases ht : ms.mapM memberProjection with
      | none => simp [ht] at h
      | some fs =>
        have he := ih ht
        simp [ht] at h
        simp [he.1, he.2, ← h, memberProjection]

private theorem associatedBody_lift {mode : AssociatedItemMode} {eof : Nat} {trees rest : List TokenTree} {body : AssociatedBody}
    (h : legacyAssociatedBody mode eof trees = .ok ((body, ()), rest)) :
    ∃ members, orderedAssociatedBody mode eof trees = .ok ((body, members), rest) ∧
      allFunctions members = true := by
  simp only [legacyAssociatedBody, parseAssociatedBody, parseAssociatedBodyWith, bind, Except.bind, pure, Except.pure] at h
  cases trees with
  | nil => contradiction
  | cons hd tail =>
    cases hd with
    | leaf => contradiction
    | group delim opening closing children =>
      cases delim <;> try contradiction
      case brace =>
        cases hr : ItemSequence.parseAssociated closing.startByte children
            (parseLegacyAssociatedMember (mode == .traitDecl) closing.startByte) with
        | error => simp [hr] at h
        | ok v =>
          rcases v with ⟨attrs, fns⟩
          simp [hr] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨members, hm, hp⟩ := sequence_lift hr (fun _ _ _ _ h => member_lift h)
          obtain ⟨ha, hf⟩ := memberProjection_all hp
          change ItemSequence.parseAssociated closing.startByte children
            (parseAssociatedMemberPrefix mode closing.startByte) = .ok (attrs, members) at hm
          have he : (⟨opening, closing, attrs, members⟩ : OrderedAssociatedBody).functionsOnly =
              ⟨opening, closing, attrs, fns⟩ := by
            unfold OrderedAssociatedBody.functionsOnly
            congr 1
            rw [← hf]
            congr 1
            funext m
            rcases m with ⟨_, m⟩
            cases m <;> rfl
          exact ⟨members, by simp [orderedAssociatedBody, parseOrderedAssociatedBodyPrefix, parseAssociatedBodyWith,
            hm, bind, Except.bind, pure, Except.pure, he], ha⟩

private theorem legacyPath_ok {ty : Ty} (h : PlainImplType ty) : requirePlainImplPath ty = .ok () := by
  have args (t : Ty) : hasImplPathArguments t = true ↔ WrittenImplArgs t := by
    cases t <;> simp [hasImplPathArguments, WrittenImplArgs, List.any_eq_true, or_assoc]
  cases ty <;> simp [PlainImplType, requirePlainImplPath, ← args, throw, pure, Except.pure] at h ⊢ <;> assumption

private theorem plainHead_ok {eof : Nat} {trees body : List TokenTree} {head : ImplHead}
    (h : parseImplHeadPrefix eof trees = .ok (head, body)) (kind : head.kind = .plain) :
    (head.traitRef.mapM fun tr => requirePlainImplPath tr.path) = .ok (head.traitRef.map fun _ => ()) ∧
      requirePlainImplPath head.selfTy = .ok () := by
  have aux {g : Option GenericParams} {c : Option WhereClause} {first self : Ty} {tr : Option ImplTrait}
      (hb : ImplHeadBranch g c first self tr .plain) :
      (tr.mapM fun t => requirePlainImplPath t.path) = .ok (tr.map fun _ => ()) ∧
        requirePlainImplPath self = .ok () := by
    cases hb with
    | plain _ _ hs ht =>
      refine ⟨?_, legacyPath_ok hs⟩
      cases tr with
      | none => rfl
      | some tr => simp [Option.mapM, legacyPath_ok (ht tr rfl)]; rfl
  cases parseImplHeadPrefix_iff.mp h with
  | written _ _ _ _ _ branch =>
    simp only at kind
    exact aux (kind ▸ branch)

private theorem trait_lift {eof : Nat} {keyword : Span} {trees rest : List TokenTree} {i : Item}
    (h : parseTraitWith legacyAssociatedBody eof keyword trees = .ok ((i, ()), rest)) :
    ∃ m, parseTraitWith orderedAssociatedBody eof keyword trees = .ok ((i, m), rest) ∧
      legacyAssociatedItem ⟨i, m⟩ = some i := by
  simp only [parseTraitWith, bind, Except.bind, pure, Except.pure] at h ⊢
  cases hh : parseTraitHeadPrefix eof trees with
  | error => simp [hh] at h
  | ok v =>
    rcases v with ⟨head, bodyInput⟩
    cases hb : legacyAssociatedBody .traitDecl eof bodyInput with
    | error => simp [hh, hb] at h
    | ok v =>
      rcases v with ⟨⟨body, ⟨⟩⟩, suffix⟩
      obtain ⟨m, ho, hm⟩ := associatedBody_lift hb
      simp [hh, hb] at h
      rcases h with ⟨rfl, rfl⟩
      rcases head with ⟨name, generics, whereClause⟩
      refine ⟨m, by simp [ho], ?_⟩
      split <;> unfold legacyAssociatedItem <;> rw [show allFunctions m = true from hm] <;> rfl

private theorem impl_lift {eof : Nat} {keyword : Span} {trees rest : List TokenTree} {i : Item}
    (h : parseImplWith legacyAssociatedBody eof keyword trees = .ok ((i, ()), rest)) :
    ∃ m, parseImplUsing parseReferenceImplHeadPrefix orderedAssociatedBody eof keyword trees = .ok ((i, m), rest) ∧
      legacyAssociatedItem ⟨i, m⟩ = some i := by
  simp only [parseImplWith, parseImplUsing, bind, Except.bind, pure, Except.pure] at h ⊢
  cases hh : parseImplHeadPrefix eof trees with
  | error => simp [hh] at h
  | ok v =>
    rcases v with ⟨head, bodyInput⟩
    have hg := referenceImplHead_of_rooted (rootedImplHead_of_legacy hh)
    cases hb : legacyAssociatedBody head.mode eof bodyInput with
    | error => simp [hh, hb] at h
    | ok v =>
      rcases v with ⟨⟨body, ⟨⟩⟩, suffix⟩
      obtain ⟨m, ho, hm⟩ := associatedBody_lift hb
      simp only [hh, hb] at h
      refine ⟨m, ?_, ?_⟩
      · simp only [hg, ho]
        rcases head with ⟨generics, first, tr, self, start, whereClause, kind⟩
        cases kind
        case plain => simpa using h
        case generic => cases tr <;> simpa using h
        case parameterized =>
          simp only [reduceCtorEq, ↓reduceIte] at h ⊢
          split at h <;> try contradiction
          next p hp =>
            split at h <;> try contradiction
            next t ht => simpa using h
      · rcases head with ⟨generics, first, tr, self, start, whereClause, kind⟩
        cases kind
        case plain =>
          have hp := plainHead_ok hh rfl
          simp at h
          rcases h with ⟨rfl, rfl⟩
          unfold legacyAssociatedItem
          rw [show allFunctions m = true from hm]
          simp [hp.1, hp.2, bind, Option.bind, Except.toOption]
        case generic =>
          cases tr <;> simp at h <;> rcases h with ⟨rfl, rfl⟩ <;>
            unfold legacyAssociatedItem <;> rw [show allFunctions m = true from hm] <;> rfl
        case parameterized =>
          simp only [reduceCtorEq, ↓reduceIte] at h
          split at h <;> try contradiction
          split at h <;> try contradiction
          rcases Except.ok.inj h with ⟨h, rfl⟩
          rcases h with ⟨rfl, _⟩
          unfold legacyAssociatedItem
          rw [show allFunctions m = true from hm]
          rfl

private def projectDecorated (item : Decorated GeneralizedItem) : Option (Decorated Item) :=
  (projectLegacyItem item.value).map fun i => ⟨item.decoration, i⟩

private theorem projectEntries_eq (items : List (Decorated GeneralizedItem)) :
    projectLegacyItems items = items.mapM projectDecorated := by
  induction items with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨dec, val⟩
    simp only [projectLegacyItems, List.mapM_cons, ih, projectDecorated]
    cases projectLegacyItem val <;> rfl

private theorem module_lift {eof : Nat} {keyword : Span} {trees rest : List TokenTree}
    {old : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item))}
    {new : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated GeneralizedItem))}
    {m : ModuleItem Item}
    (step : ∀ e ts attrs is, old e ts = .ok (attrs, is) →
      ∃ js, new e ts = .ok (attrs, js) ∧ projectLegacyItems js = some is)
    (h : parseModule eof old keyword trees = .ok (m, rest)) :
    ∃ g, parseModule eof new keyword trees = .ok (g, rest) ∧ projectLegacyItem (.moduleItem g) = some (.modItem m) := by
  simp only [parseModule, bind, Except.bind, pure, Except.pure] at h ⊢
  cases hi : parseIdentPrefix eof trees with
  | error => simp [hi] at h
  | ok v =>
    rcases v with ⟨name, afterName⟩
    simp only [hi] at h ⊢
    have hm : ∀ {body suffix}, parseModuleBodyPrefix eof old afterName = .ok (body, suffix) →
        ∃ g, parseModuleBodyPrefix eof new afterName = .ok (g, suffix) ∧
          projectLegacyItem (.moduleItem (writtenModule keyword name g)) =
            some (.modItem (writtenModule keyword name body)) := by
      intro body suffix hb
      have hspec := (parseModuleBodyPrefix_iff (fun _ _ _ _ => Iff.rfl)).mp hb
      cases hspec with
      | declaration => exact ⟨_, rfl, rfl⟩
      | @inline opening closing _ _ attrs _ hc =>
        obtain ⟨js, hn, hp⟩ := step _ _ _ _ hc
        refine ⟨.inline opening closing attrs js, ?_, ?_⟩
        · apply (parseModuleBodyPrefix_iff (fun _ _ _ _ => Iff.rfl)).mpr
          exact .inline hn
        · simp [writtenModule, projectLegacyItem, hp, bind, Option.bind]
    cases hb : parseModuleBodyPrefix eof old afterName with
    | error => simp [hb] at h
    | ok v =>
      rcases v with ⟨body, suffix⟩
      simp [hb] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨g, hg, hp⟩ := hm hb
      exact ⟨writtenModule keyword name g, by rw [hg], hp⟩

private theorem ordinaryBody_eq {eof : Nat} {vis : Option Visibility} {trees : List TokenTree}
    {old : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item))}
    (head : splitItemHead trees = .ordinary) :
    parseItemBody eof old vis trees = parseOrdinaryItem eof vis trees := by
  unfold parseOrdinaryItem parseItemBody
  split <;> first | rfl | (cases head)

private theorem splitItemHead_shape (trees : List TokenTree) :
    match splitItemHead trees with
    | .moduleItem s tail => trees = .leaf s (.word "mod") :: tail
    | .traitItem s tail => trees = .leaf s (.word "trait") :: tail
    | .implItem s tail => trees = .leaf s (.word "impl") :: tail
    | .freeTypeAlias s tail => trees = .leaf s (.word "type") :: tail
    | .ordinary => True := by
  unfold splitItemHead
  split <;> try trivial
  all_goals
    rename_i h
    split at h <;> simp_all

private theorem itemBody_lift {eof : Nat} {vis : Option Visibility} {trees rest : List TokenTree} {i : Item}
    {old : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item))}
    {new : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated GeneralizedItem))}
    (step : ∀ e ts attrs is, old e ts = .ok (attrs, is) →
      ∃ js, new e ts = .ok (attrs, js) ∧ projectLegacyItems js = some is)
    (h : parseItemBody eof old vis trees = .ok (i, rest)) :
    ∃ g, parseGeneralizedItemBody eof new vis trees = .ok (g, rest) ∧ projectLegacyItem g = some i := by
  cases hh : splitItemHead trees with
  | ordinary =>
    rw [ordinaryBody_eq hh] at h
    exact ⟨.ordinary i, by simp [parseGeneralizedItemBody, hh, h, Except.map], rfl⟩
  | freeTypeAlias keyword tail =>
    have ht := splitItemHead_shape trees
    rw [hh] at ht
    subst trees
    have noPath : ∃ d, parseSimplePathPrefix eof (.leaf keyword (.word "type") :: tail) = .error d := by
      cases tail <;> exact ⟨_, rfl⟩
    obtain ⟨d, hd⟩ := noPath
    simp [parseItemBody, parseMacroItem, parseBareMacroInvocationPrefix, hd, bind, Except.bind, Except.map] at h
  | moduleItem keyword tail =>
    have ht := splitItemHead_shape trees
    rw [hh] at ht
    subst trees
    cases hp : parseModule eof old keyword tail with
    | error => simp [parseItemBody, hp, Except.map] at h
    | ok v =>
      rcases v with ⟨m, suffix⟩
      simp [parseItemBody, hp, Except.map] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨g, hg, hproj⟩ := module_lift step hp
      exact ⟨.moduleItem g, by simp [parseGeneralizedItemBody, hh, hg, Except.map], hproj⟩
  | traitItem keyword tail =>
    have ht := splitItemHead_shape trees
    rw [hh] at ht
    subst trees
    cases hp : parseTraitWith legacyAssociatedBody eof keyword tail with
    | error => simp [parseItemBody, hp, Except.map] at h
    | ok v =>
      rcases v with ⟨⟨item, ⟨⟩⟩, suffix⟩
      simp [parseItemBody, hp, Except.map] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨m, hg, hproj⟩ := trait_lift hp
      exact ⟨.associated ⟨item, m⟩, by simp [parseGeneralizedItemBody, hh, hg, Except.map], hproj⟩
  | implItem keyword tail =>
    have ht := splitItemHead_shape trees
    rw [hh] at ht
    subst trees
    cases hp : parseImplWith legacyAssociatedBody eof keyword tail with
    | error => simp [parseItemBody, hp, Except.map] at h
    | ok v =>
      rcases v with ⟨⟨item, ⟨⟩⟩, suffix⟩
      simp [parseItemBody, hp, Except.map] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨m, hg, hproj⟩ := impl_lift hp
      exact ⟨.associated ⟨item, m⟩, by simp [parseGeneralizedItemBody, hh, hg, Except.map], hproj⟩

private theorem entry_lift {fuel eof : Nat} {attrs : List Attribute} {trees rest : List TokenTree}
    {i : Decorated Item} (h : parseDecoratedItem eof fuel attrs trees = .ok (i, rest)) :
    ∃ g, parseGeneralizedDecoratedItem eof fuel attrs trees = .ok (g, rest) ∧ projectDecorated g = some i := by
  induction fuel generalizing eof attrs trees rest i with
  | zero => contradiction
  | succ fuel ih =>
    let old := fun e ts => ItemSequence.parseModule e ts (parseDecoratedItem e fuel)
    let new := fun e ts => ItemSequence.parseModule e ts (parseGeneralizedDecoratedItem e fuel)
    have step : ∀ e ts attrs is, old e ts = .ok (attrs, is) →
        ∃ js, new e ts = .ok (attrs, js) ∧ projectLegacyItems js = some is := by
      intro e ts attrs is h
      obtain ⟨js, hj, hp⟩ := sequence_lift h (fun _ _ _ _ => ih)
      exact ⟨js, hj, (projectEntries_eq _).trans hp⟩
    simp only [parseDecoratedItem, bind, Except.bind, pure, Except.pure] at h
    cases hd : decorate attrs trees with
    | error => simp [hd] at h
    | ok v =>
      rcases v with ⟨dec, input⟩
      simp only [hd] at h
      cases hb : parseItemBody eof (fun e ts => ItemSequence.parseModule e ts (parseDecoratedItem e fuel))
          dec.visibility input with
      | error => simp [hb] at h
      | ok v =>
        rcases v with ⟨item, suffix⟩
        simp [hb] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨g, hg, hp⟩ := itemBody_lift step hb
        dsimp [new] at hg
        exact ⟨⟨dec, g⟩, by simp [parseGeneralizedDecoratedItem, hd, hg,
          bind, Except.bind, pure, Except.pure], by simp [projectDecorated, hp]⟩

public theorem Proofs.generalizedFile_of_legacy {eof : Nat} {trees : List TokenTree} {file : ItemFile}
    (h : parseItemFileTrees eof trees = .ok file) :
    ∃ selected, parseGeneralizedItemFileTrees eof trees = .ok selected ∧ projectLegacyItemFile selected = some file := by
  simp only [parseItemFileTrees, bind, Except.bind, pure, Except.pure] at h
  cases hs : ItemSequence.parse eof trees (parseDecoratedItem eof (itemBudget eof)) with
  | error => simp [hs] at h
  | ok v =>
    rcases v with ⟨attrs, items⟩
    simp [hs] at h
    subst file
    obtain ⟨js, hj, hp⟩ := sequence_lift hs (fun _ _ _ _ h => entry_lift h)
    change ItemSequence.parse eof trees (parseGeneralizedDecoratedItem eof (itemBudget eof)) = .ok (attrs, js) at hj
    exact ⟨⟨⟨0, eof⟩, attrs, js⟩, by simp [parseGeneralizedItemFileTrees, hj, bind, Except.bind, pure, Except.pure],
      by simp [projectLegacyItemFile, projectEntries_eq, hp]⟩

public theorem Proofs.generalizedItem_of_legacy {eof : Nat} {trees rest : List TokenTree} {item : Decorated Item}
    (h : parseItemPrefix eof trees = .ok (item, rest)) :
    ∃ selected, parseGeneralizedItemPrefix eof trees = .ok (selected, rest) ∧
      selected.decoration = item.decoration ∧ projectLegacyItem selected.value = some item.value := by
  simp only [parseItemPrefix, bind, Except.bind] at h
  cases hs : ItemSequence.parseOuterAttrs eof trees with
  | error => simp [hs] at h
  | ok v =>
    rcases v with ⟨attrs, input⟩
    simp only [hs] at h
    obtain ⟨g, hg, hp⟩ := entry_lift h
    cases hi : projectLegacyItem g.value with
    | none => simp [projectDecorated, hi] at hp
    | some i =>
      simp [projectDecorated, hi] at hp
      subst item
      exact ⟨g, by simp [parseGeneralizedItemPrefix, parseGeneralizedItemPrefixWithFuel, hs, hg, bind, Except.bind],
        rfl, hi⟩

end Silmaril.Languages.Rust.Grammar
