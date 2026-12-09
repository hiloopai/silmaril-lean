module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.TupleStruct.Defs
import all Silmaril.Languages.Rust.Grammar.Items

namespace Silmaril.Languages.Rust.Grammar

private theorem tupleFieldEnd_iff {eofByte : Nat} {trees rest : List TokenTree} {comma : Option Span} :
    parseComma eofByte trees "tuple fields" = .ok (comma, rest) ↔ TupleFieldEnd trees comma rest := by
  constructor
  · intro h
    unfold parseComma at h
    split at h
    · cases h; exact .eof
    · cases h; exact .comma
    · contradiction
  · intro h
    cases h <;> rfl

private theorem tupleField_iff {eofByte : Nat} {trees rest : List TokenTree} {field : Decorated TupleField} :
    parseTupleField eofByte trees = .ok (field, rest) ↔
      TupleFieldPrefix (fun input value suffix => parseTupleFieldDecorationPrefix eofByte input = .ok (value, suffix))
        (fun input value suffix => parseTyPrefix eofByte input = .ok (value, suffix)) trees field rest := by
  constructor
  · intro h
    simp only [parseTupleField, bind, Except.bind, pure, Except.pure] at h
    cases hd : parseTupleFieldDecorationPrefix eofByte trees with
    | error => simp [hd] at h
    | ok d =>
      obtain ⟨decor, afterDecor⟩ := d
      simp only [hd] at h
      cases ht : parseTyPrefix eofByte afterDecor with
      | error => simp [ht] at h
      | ok t =>
        obtain ⟨ty, afterType⟩ := t
        simp only [ht] at h
        cases hc : parseComma eofByte afterType "tuple fields" with
        | error => simp [hc] at h
        | ok c =>
          obtain ⟨comma, suffix⟩ := c
          simp only [hc] at h
          cases h
          exact .field hd ht (tupleFieldEnd_iff.mp hc)
  · rintro ⟨hd, ht, hc⟩
    simp [parseTupleField, hd, ht, tupleFieldEnd_iff.mpr hc, bind, Except.bind, pure, Except.pure]

private theorem groupEntries_iff {eofByte fuel : Nat} {trees : List TokenTree}
    {rev fields : List (Decorated TupleField)} :
    parseGroupEntries eofByte parseTupleField fuel trees rev = .ok fields ↔
      ∃ values, TupleFields (TupleFieldPrefix
        (fun input value suffix => parseTupleFieldDecorationPrefix eofByte input = .ok (value, suffix))
        (fun input value suffix => parseTyPrefix eofByte input = .ok (value, suffix))) fuel trees values ∧
        fields = rev.reverse ++ values := by
  induction fuel generalizing trees rev fields with
  | zero =>
    cases trees with
    | nil =>
      constructor
      · intro h; cases h; exact ⟨[], .empty, by simp⟩
      · rintro ⟨_, h, rfl⟩; cases h; simp [parseGroupEntries]
    | cons _ _ =>
      constructor
      · intro h; contradiction
      · rintro ⟨_, h, _⟩; cases h
  | succ fuel ih =>
    cases trees with
    | nil =>
      constructor
      · intro h; cases h; exact ⟨[], .empty, by simp⟩
      · rintro ⟨_, h, rfl⟩; cases h; simp [parseGroupEntries]
    | cons first input =>
      constructor
      · intro h
        simp only [parseGroupEntries, bind, Except.bind] at h
        cases head : parseTupleField eofByte (first :: input) with
        | error => simp [head] at h
        | ok entry =>
          obtain ⟨value, rest⟩ := entry
          simp only [head] at h
          obtain ⟨values, tail, rfl⟩ := ih.mp h
          exact ⟨value :: values, .cons (tupleField_iff.mp head) tail, by simp [List.append_assoc]⟩
      · rintro ⟨_, h, rfl⟩
        cases h with
        | @cons _ _ _ rest value values head tail =>
          have h := (ih (trees := rest) (rev := value :: rev)
            (fields := rev.reverse ++ value :: values)).mpr ⟨values, tail, by simp [List.append_assoc]⟩
          simpa [parseGroupEntries, tupleField_iff.mpr head, bind, Except.bind] using h

private theorem groupList_iff {close : Span} {children : List TokenTree}
    {fields : List (Decorated TupleField)} :
    parseGroupList parseTupleField close children = .ok fields ↔
      TupleFields (TupleFieldPrefix
        (fun input value suffix => parseTupleFieldDecorationPrefix close.startByte input = .ok (value, suffix))
        (fun input value suffix => parseTyPrefix close.startByte input = .ok (value, suffix)))
        children.length children fields := by
  unfold parseGroupList
  rw [groupEntries_iff]
  simp

public theorem Proofs.parseTupleStructPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {item : StructItem} :
    parseTupleStructPrefix eofByte trees = .ok (item, rest) ↔
      TupleStructPrefix (fun eof input value suffix => parseIdentPrefix eof input = .ok (value, suffix))
        (fun eof input value suffix => parseTupleFieldDecorationPrefix eof input = .ok (value, suffix))
        (fun eof input value suffix => parseTyPrefix eof input = .ok (value, suffix))
        eofByte trees item rest := by
  constructor
  · intro h
    unfold parseTupleStructPrefix at h
    split at h
    · rename_i keyword input
      simp only [bind, Except.bind] at h
      cases hid : parseIdentPrefix eofByte input with
      | error => simp [hid] at h
      | ok result =>
        obtain ⟨name, afterName⟩ := result
        simp only [hid, parseTupleStructAfterName] at h
        split at h
        · rename_i opening closing children afterGroup
          simp only [bind, Except.bind] at h
          cases hg : parseGroupList parseTupleField closing children with
          | error => simp [hg] at h
          | ok fields =>
            simp only [hg] at h
            split at h
            · cases h; exact .tuple hid (groupList_iff.mp hg)
            · contradiction
        · contradiction
    · contradiction
  · rintro ⟨hi, hf⟩
    simp [parseTupleStructPrefix, parseTupleStructAfterName, hi, groupList_iff.mpr hf,
      bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseItemPrefix_of_tupleStruct {eofByte : Nat} {trees input rest : List TokenTree}
    {decoration : ItemDecoration} {item : StructItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, input))
    (tuple : TupleStructPrefix (fun eof ts v suffix => parseIdentPrefix eof ts = .ok (v, suffix))
      (fun eof ts v suffix => parseTupleFieldDecorationPrefix eof ts = .ok (v, suffix))
      (fun eof ts v suffix => parseTyPrefix eof ts = .ok (v, suffix)) eofByte input item rest) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .structItem item⟩, rest) := by
  cases ha : ItemSequence.parseOuterAttrs eofByte trees with
  | error => simp [parseItemDecorationPrefix, ha, bind, Except.bind] at decor
  | ok result =>
    obtain ⟨attrs, afterAttrs⟩ := result
    have hd : decorate attrs afterAttrs = .ok (decoration, input) := by
      simpa [parseItemDecorationPrefix, ha, bind, Except.bind] using decor
    cases tuple with
    | tuple hi hf =>
      simp [parseItemPrefix, ha, itemBudget, parseDecoratedItem, hd, parseItemBody, parseStruct, hi,
        parseTupleStructAfterName, groupList_iff.mpr hf, bind, Except.bind, pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
