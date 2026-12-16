module

public import Silmaril.Prelude.ValueFamily.Defs

/-! # Optional labels, indices and addressability -/

@[expose] public section
namespace Silmaril.ValueFamily

/-- External indices can be sparse or partial. Dense declaration indices
come from Ordered, without any comparison or sorting of tags or names. -/
class Positions {Fam : Type _} (F : Fam) [Family F] where
  position? : Tag F → Option Nat

variable {Fam : Type _} (F : Fam) [Family F]

abbrev position? [Positions F] (t : Tag F) := Positions.position? (F := F) t

abbrev Labels.absent : Labels F := ⟨fun _ => none⟩
abbrev Positions.absent : Positions F := ⟨fun _ => none⟩

instance (priority := low) Ordered.positions [Ordered F] : Positions F :=
  ⟨fun t => some (ValueFamily.toFin F t).val⟩

def Positions.InOrder [Positions F] [Ordered F] : Prop :=
  ∀ t, ValueFamily.position? F t = some (toFin F t).val

/-- Mere finiteness exposes no choice of order or computable enumeration. -/
class FiniteTags : Prop where
  finite : Nonempty (Ordered F)

class Cardinality where
  count : Nat
  exact_count : ∃ o : Ordered F, o.count = count

instance (priority := low) [o : Ordered F] : Cardinality F := ⟨o.count, o, rfl⟩
instance (priority := low) [c : Cardinality F] : FiniteTags F :=
  ⟨by obtain ⟨o, _⟩ := c.exact_count; exact ⟨o⟩⟩

/-- A family-specific total order. The underlying tag type can be infinite
and can be shared with another family using a different comparison. -/
class TagOrder where
  order : LE (Tag F)
  laws : @Std.IsLinearOrder (Tag F) order

instance (priority := low) [Ordered F] : TagOrder F :=
  letI : LE (Tag F) := ⟨fun s t => toFin F s ≤ toFin F t⟩
  ⟨inferInstance, {
    le_refl := fun s => Fin.le_refl (toFin F s)
    le_trans := fun s t u => @Fin.le_trans _ (toFin F s) (toFin F t) (toFin F u)
    le_antisymm := fun _ _ h h' => Ordered.toFin_injective F (Fin.le_antisymm h h')
    le_total := fun s t => Fin.le_total (toFin F s) (toFin F t) }⟩

/-- A separately supplied comparison can disagree with declaration order. -/
def TagOrder.InOrder [Ordered F] [o : TagOrder F] : Prop :=
  ∀ a b, @LE.le _ o.order a b ↔ toFin F a ≤ toFin F b

theorem TagOrder.induced_inOrder [Ordered F] :
    @InOrder _ F _ _ (instTagOrderOfOrdered F) :=
  fun _ _ => Iff.rfl

/-- Dense enumeration of just the positional tags. All remaining tags
have no position and do not contribute to the count. -/
class Positional [Positions F] where
  count : Nat
  index? : Tag F → Option (Fin count)
  fromFin : Fin count → Tag F
  position_eq : ∀ t, position? F t = (index? t).map Fin.val
  index_from : ∀ i, index? (fromFin i) = some i
  from_index : ∀ t i, index? t = some i → fromFin i = t

instance (priority := low) [Ordered F] : Positional F where
  count := Ordered.count F
  index? t := some (toFin F t)
  fromFin := fromFin F
  position_eq _ := rfl
  index_from i := congrArg some (Ordered.to_from i)
  from_index t _ eq := (congrArg (fromFin F) (Option.some.inj eq).symm).trans (Ordered.from_to t)

/-- Display metadata may repeat. Addressing by a key requires uniqueness
only for the entries actually carrying that key. -/
def UniqueAt {α β : Type _} (key : α → Option β) (t : α) : Prop :=
  ∃ b, key t = some b ∧ ∀ s, key s = some b → s = t

def UniqueLabels [Labels F] : Prop :=
  ∀ t, (label? F t).isSome → UniqueAt (label? F) t

def Named [Labels F] : Prop := ∀ t, (label? F t).isSome

def Indexed [Positions F] : Prop := ∀ t, (position? F t).isSome

def AtLeastOne [Labels F] [Positions F] : Prop :=
  ∀ t, (label? F t).isSome ∨ (position? F t).isSome

def ExactlyOne [Labels F] [Positions F] : Prop :=
  ∀ t, (label? F t).isSome ≠ (position? F t).isSome

/-- Each projected field can be addressed unambiguously in at least one way. -/
class Struct (T : Type _) (F : Fam) [Family F] [Intersection T F] [Labels F] [Positions F] : Prop where
  addressable : ∀ t, UniqueAt (label? F) t ∨ UniqueAt (position? F) t

theorem Labels.ofInjective [Labels F] [Ordered F] (names : Fin (Ordered.count F) → String)
    (inj : Function.Injective names) (eq : ∀ t, ValueFamily.label? F t = some (names (toFin F t))) :
    Named F ∧ UniqueLabels F :=
  ⟨fun t => by rw [eq t]; rfl, fun t _ => ⟨_, eq t, fun s h =>
    Ordered.toFin_injective F (inj (Option.some.inj ((eq s).symm.trans h)))⟩⟩

theorem Positions.InOrder.unique [Ordered F] [Positions F] (h : InOrder F) (t : Tag F) :
    UniqueAt (ValueFamily.position? F) t :=
  ⟨_, h t, fun s hs => Ordered.toFin_injective F (Fin.ext (Option.some.inj ((h s).symm.trans hs)))⟩

instance (priority := low) (T : Type _) [Intersection T F] [Ordered F] [Labels F] : Struct T F :=
  ⟨fun t => .inr (Positions.InOrder.unique F (fun _ => rfl) t)⟩

/-- An addressable name and its tag determine the same declaration index. -/
theorem UniqueAt.same {α β : Type _} {key : α → Option β} {s t : α}
    (h : UniqueAt key t) (eq : key s = key t) : s = t := by
  obtain ⟨_, ht, uniq⟩ := h
  exact uniq s (eq.trans ht)

/-- A name can address one tag even in an infinite family with duplicates elsewhere. -/
structure NameRef [Labels F] (name : String) where
  tag : Tag F
  named : label? F tag = some name
  unique : ∀ s, label? F s = some name → s = tag

theorem NameRef.ordinal_iff [Labels F] [Ordered F] {n : String} (r : NameRef F n)
    (i : Fin (Ordered.count F)) : label? F (fromFin F i) = some n ↔ i = toFin F r.tag := by
  constructor
  · exact fun h => (Ordered.to_from i).symm.trans (congrArg (toFin F) (r.unique _ h))
  · intro h; subst i; simpa only [fromFin, toFin, Ordered.from_to] using r.named

end Silmaril.ValueFamily
