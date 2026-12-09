module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.GenericUnion.Defs
public import Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Items

namespace Silmaril.Languages.Rust.Grammar

private theorem entries_iff {eofByte fuel : Nat} {trees : List TokenTree}
    {rev fields : List (Decorated StructField)} :
    parseGroupEntries eofByte parseUnionFieldPrefix fuel trees rev = .ok fields ↔
      ∃ values, UnionFields (fun ts v suffix => parseUnionFieldPrefix eofByte ts = .ok (v, suffix))
        fuel trees values ∧ fields = rev.reverse ++ values := by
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
        cases head : parseUnionFieldPrefix eofByte (first :: input) with
        | error => simp [head] at h
        | ok entry =>
          obtain ⟨value, rest⟩ := entry
          simp only [head] at h
          obtain ⟨values, tail, rfl⟩ := ih.mp h
          exact ⟨value :: values, .cons head tail, by simp [List.append_assoc]⟩
      · rintro ⟨_, h, rfl⟩
        cases h with
        | @cons _ _ _ rest value values head tail =>
          have h := (ih (trees := rest) (rev := value :: rev)
            (fields := rev.reverse ++ value :: values)).mpr ⟨values, tail, by simp [List.append_assoc]⟩
          simpa [parseGroupEntries, head, bind, Except.bind] using h

private theorem fields_iff {close : Span} {children : List TokenTree}
    {fields : List (Decorated StructField)} :
    parseGroupList parseUnionFieldPrefix close children = .ok fields ↔
      UnionFields (fun ts v suffix => parseUnionFieldPrefix close.startByte ts = .ok (v, suffix))
        children.length children fields := by
  unfold parseGroupList
  rw [entries_iff]
  simp

private theorem parseUnionBody_dispatch (eofByte : Nat) (keyword : Span) (input : List TokenTree)
    (contents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (visibility : Option Visibility) :
    parseItemBody eofByte contents visibility (.leaf keyword (.word "union") :: input) =
      match parseIdentPrefix eofByte input with
      | .ok (name, afterName) => parseUnion eofByte keyword name afterName
      | .error _ => (parseMacroItem eofByte visibility (.leaf keyword (.word "union") :: input)).map
          fun (item, rest) => (.macroItem item, rest) := by
  cases h : parseIdentPrefix eofByte input <;> simp [parseItemBody, h]

private theorem parseUnion_dispatch_iff {eofByte : Nat} {keyword : Span}
    {input rest : List TokenTree} {item : GenericUnionItem}
    {contents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item))}
    {visibility : Option Visibility} :
    parseItemBody eofByte contents visibility (.leaf keyword (.word "union") :: input) =
        .ok (.genericUnionItem item, rest) ↔
      GenericUnionPrefix
        (fun ts v suffix => parseIdentPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseGenericParamsPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseWhereClausePrefix eofByte ts = .ok (v, suffix))
        (fun eof ts v suffix => parseUnionFieldPrefix eof ts = .ok (v, suffix)) keyword input item rest := by
  rw [parseUnionBody_dispatch]
  constructor
  · intro h
    cases hi : parseIdentPrefix eofByte input with
    | error =>
      simp only [hi] at h
      cases hm : parseMacroItem eofByte visibility (.leaf keyword (.word "union") :: input) <;>
        simp [hm, Except.map] at h
    | ok n =>
      obtain ⟨name, afterName⟩ := n
      simp only [hi, parseUnion, bind, Except.bind, pure, Except.pure] at h
      cases hp : parseGenericParamsPrefix eofByte afterName with
      | error => simp [hp] at h
      | ok p =>
        obtain ⟨params, afterParams⟩ := p
        simp only [hp] at h
        cases hw : parseWhereClausePrefix eofByte afterParams with
        | error => simp [hw] at h
        | ok w =>
          obtain ⟨clause, afterWhere⟩ := w
          simp only [hw] at h
          split at h
          · rename_i opening closing children suffix
            cases hf : parseGroupList parseUnionFieldPrefix closing children with
            | error => simp [hf] at h
            | ok fields =>
              simp only [hf] at h
              split at h
              · rename_i written
                cases h
                exact .brace hi hp hw written (fields_iff.mp hf)
              · simp at h
          · contradiction
  · rintro ⟨hi, hp, hw, written, hf⟩
    simp only [hi, parseUnion, hp, hw, fields_iff.mpr hf, written, ite_true,
      bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseItemPrefix_genericUnion_iff {eofByte : Nat} {keyword : Span}
    {trees input rest : List TokenTree} {decoration : ItemDecoration} {item : GenericUnionItem}
    (decor : parseItemDecorationPrefix eofByte trees = .ok (decoration, .leaf keyword (.word "union") :: input)) :
    parseItemPrefix eofByte trees = .ok (⟨decoration, .genericUnionItem item⟩, rest) ↔
      GenericUnionPrefix
        (fun ts v suffix => parseIdentPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseGenericParamsPrefix eofByte ts = .ok (v, suffix))
        (fun ts v suffix => parseWhereClausePrefix eofByte ts = .ok (v, suffix))
        (fun eof ts v suffix => parseUnionFieldPrefix eof ts = .ok (v, suffix)) keyword input item rest := by
  cases ha : ItemSequence.parseOuterAttrs eofByte trees with
  | error => simp [parseItemDecorationPrefix, ha, bind, Except.bind] at decor
  | ok result =>
    obtain ⟨attrs, afterAttrs⟩ := result
    have hd : decorate attrs afterAttrs = .ok (decoration, .leaf keyword (.word "union") :: input) := by
      simpa [parseItemDecorationPrefix, ha, bind, Except.bind] using decor
    simp only [parseItemPrefix, ha, itemBudget, parseDecoratedItem, hd, bind, Except.bind]
    rw [← parseUnion_dispatch_iff
      (contents := fun eof children => ItemSequence.parseModule eof children (parseDecoratedItem eof eofByte))
      (visibility := decoration.visibility)]
    split
    · rename_i heq
      rw [heq]
      simp
    · rename_i r heq
      rw [heq]
      cases r
      simp [pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
