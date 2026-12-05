module

public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
public import Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs
public import Silmaril.Languages.Rust.Grammar.Attribute
public import Silmaril.Languages.Rust.Grammar.Defs

namespace Silmaril.Languages.Rust.Grammar

/-- Attribute placement and forward-ordered items. `leading` permits inner
attributes before any member; `pending` contains that item's outer attrs. -/
public inductive ItemEntries {α : Type}
    (attr : List TokenTree → Option (Attribute × List TokenTree) → Prop)
    (entry : List Attribute → List TokenTree → α → List TokenTree → Prop) :
    Nat → Bool → List Attribute → List TokenTree → List Attribute → List (α) → Prop where
  | done {fuel : Nat} {leading : Bool} (stop : attr [] none) :
      ItemEntries attr entry (fuel + 1) leading [] [] [] []
  | inner {fuel : Nat} {trees next : List TokenTree} {a : Attribute} {bang : Span}
      {attrs : List Attribute} {items : List (α)}
      (read : attr trees (some (a, next))) (style : a.style = .inner bang)
      (tail : ItemEntries attr entry fuel true [] next attrs items) :
      ItemEntries attr entry (fuel + 1) true [] trees (a :: attrs) items
  | outer {fuel : Nat} {leading : Bool} {pending attrs : List Attribute}
      {trees next : List TokenTree} {a : Attribute} {items : List (α)}
      (read : attr trees (some (a, next))) (style : a.style = .outer)
      (tail : ItemEntries attr entry fuel leading (pending ++ [a]) next attrs items) :
      ItemEntries attr entry (fuel + 1) leading pending trees attrs items
  | member {fuel : Nat} {leading : Bool} {pending attrs : List Attribute} {trees next : List TokenTree}
      {value : α} {items : List (α)}
      (notDone : trees ≠ [] ∨ pending ≠ []) (noAttr : attr trees none)
      (read : entry pending trees value next)
      (tail : ItemEntries attr entry fuel false [] next attrs items) :
      ItemEntries attr entry (fuel + 1) leading pending trees attrs (value :: items)

/-- A complete file or inline-module sequence with exact sibling consumption. -/
public abbrev ItemContents {α : Type}
    (entry : Nat → List Attribute → List TokenTree → α → List TokenTree → Prop)
    (eof : Nat) (trees : List TokenTree) (attrs : List Attribute) (items : List α) : Prop :=
  ItemEntries (fun ts result => parseAttributePrefix eof ts = .ok result)
    (entry eof) (trees.length + 1) true [] trees attrs items

/-- The disjoint production choices after outer attrs and visibility.
The module rule obtains its children from the smaller-budget relation. -/
public inductive GeneralizedBodyPrefix
    (contents : Nat → List TokenTree → List Attribute → List (Decorated GeneralizedItem) → Prop)
    (eof : Nat) (vis : Option Visibility) : List TokenTree → GeneralizedItem → List TokenTree → Prop where
  | ordinary {input rest : List TokenTree} {item : Item}
      (head : splitItemHead input = .ordinary) (read : OrdinaryItemPrefix eof vis input item rest) :
      GeneralizedBodyPrefix contents eof vis input (.ordinary item) rest
  | traitItem {input tail rest : List TokenTree} {keyword : Span} {item : OrderedAssociatedItem}
      (head : splitItemHead input = .traitItem keyword tail) (read : OrderedTraitTail eof keyword tail item rest) :
      GeneralizedBodyPrefix contents eof vis input (.associated item) rest
  | implItem {input tail rest : List TokenTree} {keyword : Span} {item : OrderedAssociatedItem}
      (head : splitItemHead input = .implItem keyword tail) (read : OrderedImplTail eof keyword tail item rest) :
      GeneralizedBodyPrefix contents eof vis input (.associated item) rest
  | freeTypeAlias {input tail rest : List TokenTree} {keyword : Span} {item : FreeTypeAlias}
      (head : splitItemHead input = .freeTypeAlias keyword tail) (read : FreeTypeAliasTail eof keyword tail item rest) :
      GeneralizedBodyPrefix contents eof vis input (.freeTypeAlias item) rest
  | moduleItem {input tail afterName rest : List TokenTree} {keyword : Span} {name : Ident} {body : ModuleBody GeneralizedItem}
      (head : splitItemHead input = .moduleItem keyword tail)
      (ident : parseIdentPrefix eof tail = .ok (name, afterName))
      (read : ModuleBodyPrefix contents afterName body rest) :
      GeneralizedBodyPrefix contents eof vis input (.moduleItem (writtenModule keyword name body)) rest

/-- An item with pending attrs. Only the inline module premise descends at
smaller nesting fuel, with EOF supplied by its closing brace. -/
@[expose] public def GeneralizedEntry : Nat → Nat → List Attribute → List TokenTree →
    Decorated GeneralizedItem → List TokenTree → Prop
  | 0 => fun _ _ _ _ _ => False
  | fuel + 1 => fun eof attrs trees item rest =>
    ∃ input, parseVisibilityPrefix trees = .ok (item.decoration.visibility, input) ∧
      item.decoration.outerAttrs = attrs ∧
      GeneralizedBodyPrefix (ItemContents (GeneralizedEntry fuel)) eof item.decoration.visibility input item.value rest

/-- A complete generalized file uses the original EOF and retains all entries. -/
@[expose] public def GeneralizedFileSyntax (eof : Nat) (trees : List TokenTree) (file : GeneralizedItemFile) : Prop :=
  file.span = ⟨0, eof⟩ ∧ ItemContents (GeneralizedEntry (eof + 1)) eof trees file.innerAttrs file.items

end Silmaril.Languages.Rust.Grammar
