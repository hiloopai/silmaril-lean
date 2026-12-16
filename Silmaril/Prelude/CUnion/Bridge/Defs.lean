module

public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.CUnion.Thms
public import Silmaril.Prelude.CUnion.Rep.Build
public import Silmaril.Prelude.CLayout.Thms

/-! # Typed fields and explicit byte policies for a C union -/

@[expose] public section
namespace Silmaril.CUnion
open LayoutRep

variable {T κ : Type} {n : Nat} {variant : T → Fin n}

namespace Arms

variable (a : Arms variant) {inner : CLayout.Layout n}

/-- One model per constructor, indexed by the full resolved slot geometry. -/
abbrev Policies (inner : CLayout.Layout n) := (i : Fin n) → Fixed (a.Fields i) (inner.member i)

variable (p : a.Policies inner)

/-- Preserve all images and padding of the active arm. No selector is needed. -/
def active : Model T (fun x => inner.member (variant x)) where
  valid x := (p (variant x)).valid (a.get x)
  mask x := (p (variant x)).mask (a.get x)
  nonempty x := (p (variant x)).nonempty (a.get x)
  size_eq {x} := (p (variant x)).size_eq
  padding_irrel {x} := (p (variant x)).padding_irrel

/-- A caller may separately choose an executable selector for each policy. -/
@[instance_reducible] def selector (s : ∀ i, Selector (p i)) : Selector (a.active p) :=
  ⟨fun x => (s (variant x)).encode (a.get x), fun x => (s (variant x)).mem (a.get x)⟩

end Arms

/-- Compose two field policies for a natural two-member struct arm. The
whole layout must still match the slot in the generated union. -/
def Frame.pair {S : Type} {l r : Layout} (left : Fixed S l) (right : Fixed T r) :
    Frame (S × T) (CLayout.aggregate .struct false [l, r].get).field :=
  let slots := CLayout.aggregate .struct false [l, r].get
  { header := l
    active _ := r
    start := slots.offset 1
    ordered := Frame.header_le slots rfl
    fits _ := slots.bound 1
    prefixModel := left.comap Prod.fst
    payloadModel := right.comap Prod.snd }

/-- Lift a code reader to the original value. Recovery on the declared codes
suffices. Pass this to the tagged frame's `fixedTag` to exclude cross-arm puns. -/
def Tags.reader [DecidableEq κ] (tags : Tags κ n) (variant : T → Fin n)
    {l : Layout} {header : Fixed κ l}
    (d : Discriminator (header.comap tags.value) tags.value) :
    Discriminator (header.comap (tags.value ∘ variant)) variant :=
  .ofCode variant tags.value tags.index? tags.index_value ⟨d.read, fun h => d.recovers h⟩

end Silmaril.CUnion
