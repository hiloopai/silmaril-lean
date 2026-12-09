module

public import Silmaril.Languages.Rust.Grammar.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Thms
import all Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Grammar

private theorem type_iff {mode : AssociatedItemMode} {eofByte : Nat} {keyword : Span}
    {trees rest : List TokenTree} {item : AssociatedTypeItem} :
    parseAssociatedType mode eofByte keyword trees = .ok (item, rest) ↔
      AssociatedTypePrefix
        (fun ts v suffix => parseIdentPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseTyPrefix eofByte ts = .ok (v, suffix)) keyword mode trees item rest := by
  constructor
  · intro h
    simp only [parseAssociatedType, bind, Except.bind, pure, Except.pure] at h
    cases hi : parseIdentPrefix eofByte trees with
    | error => simp [hi] at h
    | ok n =>
      obtain ⟨name, afterName⟩ := n
      simp only [hi] at h
      cases mode with
      | traitDecl =>
        dsimp at h
        split at h
        · cases h; exact .required hi
        · contradiction
      | traitImpl =>
        dsimp at h
        split at h
        · rename_i eq spacing rhs
          cases ht : parseTyPrefix eofByte rhs with
          | error => simp [ht] at h
          | ok t =>
            obtain ⟨ty, afterType⟩ := t
            simp only [ht] at h
            split at h
            · cases h; exact .definition hi ht
            · contradiction
        · contradiction
      | inherentImpl => contradiction
  · intro h
    cases h with
    | required hi => simp [parseAssociatedType, hi, bind, Except.bind, pure, Except.pure]
    | definition hi ht => simp [parseAssociatedType, hi, ht, bind, Except.bind, pure, Except.pure]

private theorem decimal_before_semi (eofByte : Nat) (literal semi : Span) (digits : String)
    (spacing : Spacing) (rest : List TokenTree) :
    Parser.expressionPrefix .legacy 8 eofByte (.leaf literal (.decimal digits) :: .leaf semi (.punct ';' spacing) :: rest) =
      .ok (.natLit literal digits, .leaf semi (.punct ';' spacing) :: rest) := by
  rw [Parser.expressionPrefix_legacy]
  apply localLetInitPrefix_of_precedence
  refine .stop (.atomWithSuffix (atom := .natLit literal digits)
    (afterAtom := .leaf semi (.punct ';' spacing) :: rest) ?_ ?_ ?_ ?_) ?_
  · simp [StartsPunct]
  · simp [StartsPunct]
  · rfl
  · exact .stop (by simp [StartsCall]) (by simp [StartsMethodDot, StartsPunct])
  · rintro ⟨_, h⟩; cases h

private theorem constEnd_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {trees rest : List TokenTree} {body : AssociatedConstBody} {semi : Span} :
    parseAssociatedConstBody mode eofByte trees = .ok (body, semi, rest) ↔
      AssociatedConstEnd mode trees body semi rest := by
  constructor
  · intro h
    unfold parseAssociatedConstBody at h
    split at h
    · simp only [parseAssociatedConstInit, bind, Except.bind, pure, Except.pure] at h
      split at h
      · split at h
        · simp only [decimal_before_semi] at h
          cases h
          exact .initialized
        · contradiction
      · contradiction
    · cases mode <;> cases h
      exact .required
    · contradiction
  · intro h
    cases h with
    | required => rfl
    | initialized => simp [parseAssociatedConstBody, parseAssociatedConstInit, decimal_before_semi,
        bind, Except.bind, pure, Except.pure]

private theorem const_iff {mode : AssociatedItemMode} {eofByte : Nat} {keyword : Span}
    {vis : Option Visibility} {trees rest : List TokenTree} {item : AssociatedConstItem} :
    parseAssociatedConst mode eofByte keyword vis trees = .ok (item, rest) ↔
      (mode = .inherentImpl ∨ vis = none) ∧ AssociatedConstPrefix
        (fun ts v suffix => parseIdentPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseTyPrefix eofByte ts = .ok (v, suffix)) keyword mode trees item rest := by
  have gate : (if mode != .inherentImpl then rejectItemVisibility vis "trait associated constants"
      else pure ()) = (.ok () : Except Diagnostic Unit) ↔ mode = .inherentImpl ∨ vis = none := by
    cases mode <;> cases vis <;> simp [rejectItemVisibility, throw, pure, Except.pure] <;> decide
  constructor
  · intro h
    unfold parseAssociatedConst at h
    change (Except.bind (if mode != .inherentImpl then rejectItemVisibility vis "trait associated constants"
      else pure ()) _) = _ at h
    generalize hg : (if mode != .inherentImpl then rejectItemVisibility vis "trait associated constants"
      else pure ()) = g at h
    cases g with
    | error => contradiction
    | ok u =>
      cases u
      have hv := gate.mp hg
      simp only [Except.bind, bind, pure, Except.pure] at h
      cases hi : parseIdentPrefix eofByte trees with
      | error => simp [hi] at h
      | ok n =>
        obtain ⟨name, afterName⟩ := n
        simp only [hi] at h
        cases hs : splitSimplePathSeparator afterName with
        | some => simp [hs, throw] at h
        | none =>
          simp only [hs] at h
          split at h
          · rename_i colon spacing afterColon
            cases ht : parseTyPrefix eofByte afterColon with
            | error => simp [ht] at h
            | ok t =>
              obtain ⟨ty, afterType⟩ := t
              simp only [ht] at h
              cases he : parseAssociatedConstBody mode eofByte afterType with
              | error => simp [he] at h
              | ok endPart =>
                obtain ⟨body, semi, suffix⟩ := endPart
                simp only [he] at h
                cases h
                exact ⟨hv, .written hi hs ht (constEnd_iff.mp he)⟩
          · contradiction
  · rintro ⟨hv, hp⟩
    cases hp with
    | written hi hs ht he =>
      unfold parseAssociatedConst
      change (Except.bind (if mode != .inherentImpl then rejectItemVisibility vis "trait associated constants"
        else pure ()) _) = _
      rw [gate.mpr hv]
      simp [hi, hs, ht, constEnd_iff.mpr he, bind, Except.bind, pure, Except.pure]

private theorem macroEnd_iff {eofByte : Nat} {d : Delimiter} {trees rest : List TokenTree} {semi : Option Span} :
    parseMacroItemTerminator eofByte d trees "macro invocation" = .ok (semi, rest) ↔
      AssociatedMacroEnd d trees semi rest := by
  constructor
  · intro h
    cases d with
    | brace => cases h; exact .brace
    | paren | bracket =>
      unfold parseMacroItemTerminator at h
      split at h
      · contradiction
      · cases h; apply AssociatedMacroEnd.semi; decide
      · contradiction
  · intro h
    cases h with
    | brace => rfl
    | semi hd => cases d <;> first | rfl | contradiction

private theorem macroItem_iff {eofByte : Nat} {vis : Option Visibility}
    {trees rest : List TokenTree} {item : MacroItem} :
    parseMacroItem eofByte vis trees = .ok (item, rest) ↔
      vis = none ∧ ∃ afterGroup, BareMacroInvocationPrefix trees item.invocation afterGroup ∧
        AssociatedMacroEnd item.invocation.payload.delimiter afterGroup item.semiSpan rest := by
  constructor
  · intro h
    simp only [parseMacroItem, bind, Except.bind, pure, Except.pure] at h
    cases hi : parseBareMacroInvocationPrefix eofByte trees with
    | error => simp [hi] at h
    | ok p =>
      obtain ⟨invocation, afterGroup⟩ := p
      simp only [hi] at h
      cases vis with
      | some _ => simp [rejectItemVisibility, throw] at h
      | none =>
        simp only [rejectItemVisibility, pure, Except.pure] at h
        cases he : parseMacroItemTerminator eofByte invocation.payload.delimiter afterGroup "macro invocation" with
        | error => simp [he] at h
        | ok p =>
          obtain ⟨semi, suffix⟩ := p
          simp only [he] at h
          cases h
          exact ⟨rfl, afterGroup, parseBareMacroInvocationPrefix_sound hi, macroEnd_iff.mp he⟩
  · rintro ⟨rfl, afterGroup, hi, he⟩
    cases item
    simp [parseMacroItem, parseBareMacroInvocationPrefix_complete (eofByte := eofByte) hi,
      rejectItemVisibility, macroEnd_iff.mpr he, bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseAssociatedMemberPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {attrs : List Attribute} {trees rest : List TokenTree} {item : Decorated AssociatedItem} :
    parseAssociatedMemberPrefix mode eofByte attrs trees = .ok (item, rest) ↔
      CheckedAssociatedMember mode eofByte attrs trees item rest := by
  constructor
  · intro h
    simp only [parseAssociatedMemberPrefix, decorate, bind, Except.bind, pure, Except.pure] at h
    cases hv : parseVisibilityPrefix trees with
    | error => simp [hv] at h
    | ok v =>
      obtain ⟨vis, input⟩ := v
      simp only [hv] at h
      split at h
      · rename_i keyword suffix
        cases vis with
        | some v => simp [rejectItemVisibility, throw] at h
        | none =>
          simp only [rejectItemVisibility, pure, Except.pure] at h
          cases hm : parseAssociatedType mode eofByte keyword suffix with
          | error => simp [hm] at h
          | ok out =>
            obtain ⟨value, tail⟩ := out
            simp only [hm] at h
            cases h
            exact .typeItem hv (type_iff.mp hm)
      · rename_i keyword suffix
        cases hf : parseAssociatedFnPrefix eofByte (mode == .traitDecl) (.leaf keyword (.word "fn") :: suffix) with
        | error => simp [hf] at h
        | ok out =>
          obtain ⟨value, tail⟩ := out
          simp only [hf] at h
          cases h
          exact .function hv hf
      · rename_i keyword tail
        cases hc : parseAssociatedConst mode eofByte keyword vis tail with
        | error => simp [hc] at h
        | ok out =>
          obtain ⟨value, suffix⟩ := out
          simp only [hc] at h
          cases h
          exact .constItem hv (const_iff.mp hc).1 (const_iff.mp hc).2
      · rename_i notType notFn notConst
        cases hm : parseMacroItem eofByte vis input with
        | error => simp [hm] at h
        | ok out =>
          obtain ⟨value, tail⟩ := out
          simp only [hm] at h
          cases h
          obtain ⟨rfl, _, invocation, ending⟩ := macroItem_iff.mp hm
          cases value
          exact .macroItem hv notType notFn notConst invocation ending
  · intro h
    cases h with
    | typeItem hv hm =>
      simp [parseAssociatedMemberPrefix, decorate, hv, rejectItemVisibility, type_iff.mpr hm,
        bind, Except.bind, pure, Except.pure]
    | function hv hf =>
      simp only [parseAssociatedMemberPrefix, decorate, hv, bind, Except.bind, pure, Except.pure, hf]
    | constItem hv hvis hc =>
      simp only [parseAssociatedMemberPrefix, decorate, hv, bind, Except.bind, pure, Except.pure,
        const_iff.mpr ⟨hvis, hc⟩]
    | @macroItem _ _ _ value semi hv _ _ _ invocation ending =>
      have hm := (macroItem_iff (eofByte := eofByte) (item := ⟨value, semi⟩)).mpr
        ⟨rfl, _, invocation, ending⟩
      simp only [parseAssociatedMemberPrefix, decorate, hv, bind, Except.bind, pure, Except.pure, hm]

private theorem entries_iff {α : Type} {eofByte fuel : Nat}
    {parse : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {entry : List Attribute → List TokenTree → α → List TokenTree → Prop}
    (entry_iff : ∀ {as ts a rest}, parse as ts = .ok (a, rest) ↔ entry as ts a rest)
    {trees : List TokenTree} {innerRev outerRev : List Attribute} {itemsRev : List α}
    {outAttrs : List Attribute} {outItems : List α} :
    ItemSequence.contents "trait or impl body" eofByte parse
      fuel trees innerRev outerRev itemsRev = .ok (outAttrs, outItems) ↔
      ∃ attrs items, AssociatedEntriesOf (fun ts result => parseAttributePrefix eofByte ts = .ok result)
        entry fuel itemsRev.isEmpty outerRev.reverse trees attrs items ∧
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
            cases hm : parse outerRev.reverse trees with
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
                (entry_iff.mp hm) tail, rfl, by simp [List.append_assoc]⟩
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
        have hparse := entry_iff.mpr hm
        simpa [ItemSequence.contents, ha, hd, ho, hparse, bind, Except.bind] using h

public theorem Proofs.parseAssociated_entries_iff {α : Type} {eofByte : Nat} {trees : List TokenTree}
    {parse : List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree)}
    {entry : List Attribute → List TokenTree → α → List TokenTree → Prop}
    (entry_iff : ∀ {as ts a rest}, parse as ts = .ok (a, rest) ↔ entry as ts a rest)
    {attrs : List Attribute} {members : List α} :
    ItemSequence.parseAssociated eofByte trees parse = .ok (attrs, members) ↔
      AssociatedEntriesOf (fun ts result => parseAttributePrefix eofByte ts = .ok result)
        entry (trees.length + 1) true [] trees attrs members := by
  unfold ItemSequence.parseAssociated
  rw [entries_iff entry_iff]
  simp

private theorem entriesOf_legacy {attr entry fuel leading pending trees attrs members} :
    AssociatedEntriesOf attr entry fuel leading pending trees attrs members ↔
      AssociatedEntries attr entry fuel leading pending trees attrs members := by
  constructor
  · intro h
    induction h with
    | done h => exact .done h
    | inner ha hs _ ih => exact .inner ha hs ih
    | outer ha hs _ ih => exact .outer ha hs ih
    | member hn ha hm _ ih => exact .member hn ha hm ih
  · intro h
    induction h with
    | done h => exact .done h
    | inner ha hs _ ih => exact .inner ha hs ih
    | outer ha hs _ ih => exact .outer ha hs ih
    | member hn ha hm _ ih => exact .member hn ha hm ih

private theorem contents_iff {mode : AssociatedItemMode} {eofByte : Nat} {trees : List TokenTree}
    {attrs : List Attribute} {members : List (Decorated AssociatedItem)} :
    ItemSequence.parseAssociated eofByte trees (parseAssociatedMemberPrefix mode eofByte) = .ok (attrs, members) ↔
      AssociatedEntries (fun ts result => parseAttributePrefix eofByte ts = .ok result)
        (CheckedAssociatedMember mode eofByte) (trees.length + 1) true [] trees attrs members := by
  exact (Proofs.parseAssociated_entries_iff Proofs.parseAssociatedMemberPrefix_iff).trans entriesOf_legacy

public theorem Proofs.parseOrderedAssociatedBodyPrefix_iff {mode : AssociatedItemMode} {eofByte : Nat}
    {trees rest : List TokenTree} {body : OrderedAssociatedBody} :
    parseOrderedAssociatedBodyPrefix mode eofByte trees = .ok (body, rest) ↔
      CheckedOrderedAssociatedBody mode trees body rest := by
  constructor
  · intro h
    simp only [parseOrderedAssociatedBodyPrefix, parseAssociatedBodyWith, bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i opening closing children suffix
      cases hc : ItemSequence.parseAssociated closing.startByte children
          (parseAssociatedMemberPrefix mode closing.startByte) with
      | error => simp [hc] at h
      | ok result =>
        obtain ⟨attrs, members⟩ := result
        simp only [hc] at h
        cases h
        exact .brace (contents_iff.mp hc)
    · contradiction
  · rintro ⟨h⟩
    simp [parseOrderedAssociatedBodyPrefix, parseAssociatedBodyWith, contents_iff.mpr h,
      bind, Except.bind, pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
