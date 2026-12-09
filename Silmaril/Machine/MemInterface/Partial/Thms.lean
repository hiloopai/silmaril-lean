module

public import Silmaril.Machine.MemInterface.Partial.Defs
public import Mathlib.Order.Bounds.Basic
import Silmaril.Proofs.Machine.MemInterface.Partial.Category

/-!
# Partial adapters, their order and their ordinary category

`⊥` and `⊓` have the usual order laws. A binary least upper bound exists
exactly when both graphs agree on overlapping inputs. In that case
`isLUB_union` identifies it with the pointwise union.

`Interface.Partial` carries the category of partial adapters.
`Interface.toPartial` keeps the underlying interface and faithfully maps
each total adapter to its two graphs.
-/

@[expose] public section

universe uCmd uReply vCmd vReply wCmd wReply xCmd xReply

namespace Silmaril.Machine.MemInterface.Interface

open CategoryTheory

namespace PartialHom

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {f g u : PartialHom A B}
variable {c : A.Cmd} {d : B.Cmd} {rB : B.Reply d} {rA : A.Reply c}

theorem le_def : f ≤ g ↔
    (∀ {c d}, f.request c d → g.request c d) ∧
    (∀ {c d rB rA}, f.reply c d rB rA → g.reply c d rB rA) := Iff.rfl

@[simp] theorem not_request_bot : ¬ (⊥ : PartialHom A B).request c d := id

@[simp] theorem not_reply_bot : ¬ (⊥ : PartialHom A B).reply c d rB rA := id

@[simp] theorem request_inf : (f ⊓ g).request c d ↔ f.request c d ∧ g.request c d :=
  Iff.rfl

@[simp] theorem reply_inf :
    (f ⊓ g).reply c d rB rA ↔ f.reply c d rB rA ∧ g.reply c d rB rA :=
  Iff.rfl

@[simp] theorem request_union (h : Compatible f g) :
    (union f g h).request c d ↔ f.request c d ∨ g.request c d := Iff.rfl

@[simp] theorem reply_union (h : Compatible f g) :
    (union f g h).reply c d rB rA ↔ f.reply c d rB rA ∨ g.reply c d rB rA :=
  Iff.rfl

theorem le_union_left (h : Compatible f g) : f ≤ union f g h := ⟨Or.inl, Or.inl⟩

theorem le_union_right (h : Compatible f g) : g ≤ union f g h := ⟨Or.inr, Or.inr⟩

theorem union_le (h : Compatible f g) (hf : f ≤ u) (hg : g ≤ u) : union f g h ≤ u :=
  ⟨fun x => x.elim hf.1 hg.1, fun x => x.elim hf.2 hg.2⟩

theorem isLUB_union (h : Compatible f g) : IsLUB {f, g} (union f g h) := by
  rw [IsLUB, upperBounds_insert, upperBounds_singleton]
  exact ⟨⟨le_union_left h, le_union_right h⟩, fun _ hu => union_le h hu.1 hu.2⟩

theorem compatible_of_le (hf : f ≤ u) (hg : g ≤ u) : Compatible f g where
  request x y := u.request_unique (hf.1 x) (hg.1 y)
  reply x y := u.reply_unique (hf.2 x) (hg.2 y)

theorem Compatible.symm (h : Compatible f g) : Compatible g f :=
  compatible_of_le (le_union_right h) (le_union_left h)

/-- Every common extension forces agreement in both graphs. -/
theorem compatible_iff_exists_upperBound : Compatible f g ↔ ∃ u, f ≤ u ∧ g ≤ u :=
  ⟨fun h => ⟨union f g h, le_union_left h, le_union_right h⟩,
   fun ⟨_, hf, hg⟩ => compatible_of_le hf hg⟩

theorem compatible_iff_exists_isLUB : Compatible f g ↔ ∃ u, IsLUB {f, g} u :=
  ⟨fun h => ⟨union f g h, isLUB_union h⟩,
   fun ⟨_, hu⟩ => compatible_of_le (hu.1 (by simp)) (hu.1 (by simp))⟩

@[simp] theorem request_requestOnly (c₀ : A.Cmd) (d₀ : B.Cmd) :
    (requestOnly c₀ d₀).request c d ↔ c = c₀ ∧ d = d₀ := Iff.rfl

@[simp] theorem not_reply_requestOnly (c₀ : A.Cmd) (d₀ : B.Cmd) :
    ¬ (requestOnly c₀ d₀).reply c d rB rA := id

/-- A request can be observed by order comparison, independently of replies. -/
@[simp] theorem requestOnly_le_iff : requestOnly c d ≤ f ↔ f.request c d :=
  ⟨fun h => h.1 ⟨rfl, rfl⟩, fun h => ⟨fun ⟨rfl, rfl⟩ => h, False.elim⟩⟩

@[simp] theorem requestOnly_ne_bot : requestOnly c d ≠ ⊥ :=
  fun h => not_request_bot (requestOnly_le_iff.mp h.le)

@[simp] theorem request_ofHom (m : Hom A B) : (ofHom m).request c d ↔ m.cmdMap c = d :=
  eq_comm

@[simp] theorem reply_ofHom (m : Hom A B) (b : B.Reply (m.cmdMap c)) :
    (ofHom m).reply c (m.cmdMap c) b rA ↔ m.replyMap c b = rA :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Extension between total graphs forces equality of the original adapters,
including their dependent reply maps. -/
@[simp] theorem ofHom_le_ofHom_iff {m n : Hom A B} : ofHom m ≤ ofHom n ↔ m = n := by
  refine ⟨fun h => Hom.ext_of_eq (fun c => h.1 (c := c) rfl) ?_, fun e => e ▸ le_rfl⟩
  intro c b
  exact (h.2 (c := c) (rB := b) ⟨rfl, rfl⟩).elim fun _ hr => hr.symm

theorem ofHom_injective : Function.Injective (ofHom (A := A) (B := B)) :=
  fun _ _ h => ofHom_le_ofHom_iff.mp h.le

/-! ## Composition and identities -/

variable {C : Interface.{wCmd, wReply}} {D : Interface.{xCmd, xReply}}

@[simp] theorem request_identity (x y : A.Cmd) :
    (identity A).request x y ↔ x = y := eq_comm

theorem reply_identity (x y : A.Cmd) (b : A.Reply y) (a : A.Reply x) :
    (identity A).reply x y b a ↔ ∃ h : y = x, (h ▸ b) = a := Iff.rfl

theorem request_comp (f : PartialHom A B) (g : PartialHom B C) (x : A.Cmd) (z : C.Cmd) :
    (f.comp g).request x z ↔ ∃ y, f.request x y ∧ g.request y z := Iff.rfl

theorem reply_comp (f : PartialHom A B) (g : PartialHom B C) (x : A.Cmd) (z : C.Cmd)
    (rC : C.Reply z) (rA : A.Reply x) :
    (f.comp g).reply x z rC rA ↔ ∃ y rB, f.reply x y rB rA ∧ g.reply y z rC rB :=
  Iff.rfl

/-- A request with no adapted replies still passes through the next adapter. -/
theorem requestOnly_comp {g : PartialHom B C} {e : C.Cmd} (h : g.request d e) :
    (requestOnly c d).comp g = requestOnly c e := by
  have he (z) : g.request d z ↔ z = e := ⟨fun k => g.request_unique k h, fun k => k.symm ▸ h⟩
  apply ext <;> simp [request_comp, reply_comp, he, and_assoc]

theorem comp_mono {f f' : PartialHom A B} {g g' : PartialHom B C}
    (hf : f ≤ f') (hg : g ≤ g') : f.comp g ≤ f'.comp g' :=
  ⟨fun ⟨y, h, k⟩ => ⟨y, hf.1 h, hg.1 k⟩,
   fun ⟨y, b, h, k⟩ => ⟨y, b, hf.2 h, hg.2 k⟩⟩

@[simp] theorem id_comp (f : PartialHom A B) : (identity A).comp f = f :=
  Proofs.Machine.MemInterface.Partial.id_comp f

@[simp] theorem comp_id (f : PartialHom A B) : f.comp (identity B) = f :=
  Proofs.Machine.MemInterface.Partial.comp_id f

theorem comp_assoc (f : PartialHom A B) (g : PartialHom B C) (h : PartialHom C D) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Proofs.Machine.MemInterface.Partial.comp_assoc f g h

@[simp] theorem ofHom_id (A : Interface) : ofHom (𝟙 A) = identity A := rfl

theorem ofHom_homComp (f : Hom A B) (g : Hom B C) :
    ofHom (f.comp g) = (ofHom f).comp (ofHom g) :=
  Proofs.Machine.MemInterface.Partial.ofHom_homComp f g

theorem ofHom_comp {A B C : Interface.{uCmd, uReply}} (f : A ⟶ B) (g : B ⟶ C) :
    ofHom (f ≫ g) = (ofHom f).comp (ofHom g) :=
  ofHom_homComp f g

end PartialHom

/-! ## Ordinary category and faithful graph functor -/

namespace Partial

instance instCategory : Category Partial.{uCmd, uReply} where
  Hom X Y := PartialHom X.toInterface Y.toInterface
  id X := PartialHom.identity X.toInterface
  comp f g := PartialHom.comp f g
  id_comp := PartialHom.id_comp
  comp_id := PartialHom.comp_id
  assoc := PartialHom.comp_assoc

theorem id_def (X : Partial) : 𝟙 X = PartialHom.identity X.toInterface := rfl

theorem comp_def {X Y Z : Partial} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = PartialHom.comp f g := rfl

end Partial

/-- Retag each interface and map a total arrow to its request and reply graphs. -/
def toPartial : Interface.{uCmd, uReply} ⥤ Partial.{uCmd, uReply} where
  obj := Partial.ofInterface
  map := PartialHom.ofHom
  map_id := PartialHom.ofHom_id
  map_comp := PartialHom.ofHom_comp

@[simp] theorem toPartial_obj_toInterface (A : Interface) :
    (toPartial.obj A).toInterface = A := rfl

@[simp] theorem toPartial_obj_of_toInterface (X : Partial) :
    toPartial.obj X.toInterface = X := rfl

theorem toPartial_map {A B : Interface} (f : A ⟶ B) :
    toPartial.map f = PartialHom.ofHom f := rfl

instance toPartial_faithful : toPartial.{uCmd, uReply}.Faithful where
  map_injective h := PartialHom.ofHom_injective h

end Silmaril.Machine.MemInterface.Interface
