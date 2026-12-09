module

public import Silmaril.Machine.MemInterface.Partial.Defs
public import Mathlib.Order.Bounds.Basic

/-!
# Extension and compatible joins of partial adapters

`⊥` and `⊓` have the usual order laws. A binary least upper bound exists
exactly when both graphs agree on overlapping inputs. In that case
`isLUB_union` identifies it with the pointwise union.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Interface.PartialHom

variable {A B : Interface} {f g u : PartialHom A B}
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
  Iff.rfl

@[simp] theorem reply_ofHom (m : Hom A B) (b : B.Reply (m.cmdMap c)) :
    (ofHom m).reply c (m.cmdMap c) b rA ↔ m.replyMap c b = rA :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Extension between total graphs forces equality of the original adapters,
including their dependent reply maps. -/
@[simp] theorem ofHom_le_ofHom_iff {m n : Hom A B} : ofHom m ≤ ofHom n ↔ m = n := by
  refine ⟨fun h => Hom.ext_of_eq (fun c => (h.1 (c := c) rfl).symm) ?_, fun e => e ▸ le_rfl⟩
  intro c b
  exact (h.2 (c := c) (rB := b) ⟨rfl, rfl⟩).elim fun _ hr => hr.symm

theorem ofHom_injective : Function.Injective (ofHom (A := A) (B := B)) :=
  fun _ _ h => ofHom_le_ofHom_iff.mp h.le

end Silmaril.Machine.MemInterface.Interface.PartialHom
