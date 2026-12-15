module

public import Silmaril.SSA.Krishnaswami.Seg.Base.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Base

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Base.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

theorem ext' {A B : Obs E X} (h1 : ∀ m x, (m, x) ∈ A.ex ↔ (m, x) ∈ B.ex)
    (h2 : ∀ d, d ∈ A.dead ↔ d ∈ B.dead) (h3 : A.inf ↔ B.inf) : A = B :=
  proof_ext' h1 h2 h3

theorem Le.refl (A : Obs E X) : Le A A := ⟨subset_rfl, subset_rfl, id⟩

theorem Le.antisymm {A B : Obs E X} (h : Le A B) (h' : Le B A) : A = B :=
  ext' (fun _ _ => ⟨fun a => h.1 a, fun a => h'.1 a⟩) (fun _ => ⟨fun a => h.2.1 a, fun a => h'.2.1 a⟩)
    ⟨h.2.2, h'.2.2⟩

@[simp] theorem mem_ret_ex {m : Mark} {x y : X} :
    (m, y) ∈ (ret x : Obs E X).ex ↔ m = 1 ∧ y = x :=
  proof_mem_ret_ex

@[simp] theorem ret_dead (x : X) : (ret x : Obs E X).dead = ∅ :=
  proof_ret_dead x

@[simp] theorem ret_inf (x : X) : (ret x : Obs E X).inf ↔ False :=
  proof_ret_inf x

theorem mem_bind_ex {A : Obs E X} {f : X → Obs E Y} {m : Mark} {y : Y} :
    (m, y) ∈ (bind A f).ex ↔ ∃ m₁ x m₂, (m₁, x) ∈ A.ex ∧ (m₂, y) ∈ (f x).ex ∧ m = m₁ * m₂ :=
  Iff.rfl

theorem mem_bind_dead {A : Obs E X} {f : X → Obs E Y} {d : E} :
    d ∈ (bind A f).dead ↔ d ∈ A.dead ∨ ∃ m x, (m, x) ∈ A.ex ∧ d ∈ (f x).dead :=
  Iff.rfl

theorem bind_inf {A : Obs E X} {f : X → Obs E Y} :
    (bind A f).inf ↔ A.inf ∨ ∃ m x, (m, x) ∈ A.ex ∧ (f x).inf :=
  Iff.rfl

theorem mem_map_ex {A : Obs E X} {t : X → Y} {m : Mark} {y : Y} :
    (m, y) ∈ (map t A).ex ↔ ∃ x, (m, x) ∈ A.ex ∧ t x = y :=
  Iff.rfl

@[simp] theorem map_dead (A : Obs E X) (t : X → Y) : (map t A).dead = A.dead :=
  proof_map_dead A t

@[simp] theorem map_inf (A : Obs E X) (t : X → Y) : (map t A).inf ↔ A.inf :=
  proof_map_inf A t

/-! ## The laws of a monad -/

theorem ret_bind (x : X) (f : X → Obs E Y) : bind (ret x) f = f x :=
  proof_ret_bind x f

theorem bind_ret (A : Obs E X) : bind A ret = A :=
  proof_bind_ret A

theorem bind_assoc (A : Obs E X) (f : X → Obs E Y) (g : Y → Obs E Z) :
    bind (bind A f) g = bind A fun x => bind (f x) g :=
  proof_bind_assoc A f g

/-- Sequencing with a function is the image. -/
theorem bind_ret_eq_map (A : Obs E X) (t : X → Y) : (bind A fun x => ret (t x)) = map t A :=
  proof_bind_ret_eq_map A t

theorem map_id (A : Obs E X) : map (fun x => x) A = A := by
  rw [← bind_ret_eq_map, bind_ret]

theorem map_map (A : Obs E X) (t : X → Y) (t' : Y → Z) : map t' (map t A) = map (fun x => t' (t x)) A :=
  proof_map_map A t t'

theorem map_bind (A : Obs E X) (f : X → Obs E Y) (t : Y → Z) :
    map t (bind A f) = bind A fun x => map t (f x) :=
  proof_map_bind A f t

theorem bind_map (A : Obs E X) (t : X → Y) (f : Y → Obs E Z) :
    bind (map t A) f = bind A fun x => f (t x) :=
  proof_bind_map A t f

theorem map_ret (x : X) (t : X → Y) : map t (ret x : Obs E X) = ret (t x) := by
  rw [← bind_ret_eq_map, ret_bind]

/-- `bind` is monotone. -/
theorem bind_mono {A B : Obs E X} {f g : X → Obs E Y} (h : Le A B) (h' : ∀ x, Le (f x) (g x)) :
    Le (bind A f) (bind B g) :=
  proof_bind_mono h h'

theorem map_mono {A B : Obs E X} (t : X → Y) (h : Le A B) : Le (map t A) (map t B) :=
  ⟨fun _ ⟨x, hx, e⟩ => ⟨x, h.1 hx, e⟩, h.2.1, h.2.2⟩

section Rounds

variable {Y' : Type*} {Z' : Type*}

variable {lab : E → Z → Prop} {f : Z → Obs E (Y ⊕ Z)}

theorem mem_dagger_ex {z : Z} {m : Mark} {y : Y} :
    (m, y) ∈ (dagger lab f z).ex ↔
      ∃ m₁ z₁ m₂, Reach f m₁ z z₁ ∧ (m₂, Sum.inl y) ∈ (f z₁).ex ∧ m = m₁ * m₂ :=
  Iff.rfl

theorem mem_dagger_dead {z : Z} {d : E} :
    d ∈ (dagger lab f z).dead ↔
      ∃ m z₁, Reach f m z z₁ ∧ (d ∈ (f z₁).dead ∨ SilAt lab f d z₁) :=
  Iff.rfl

theorem dagger_inf {z : Z} :
    (dagger lab f z).inf ↔ (∃ m z₁, Reach f m z z₁ ∧ (f z₁).inf) ∨ InfM f z :=
  Iff.rfl

theorem Reach.single {m : Mark} {z z' : Z} (h : (m, Sum.inr z') ∈ (f z).ex) : Reach f m z z' := by
  have := Reach.head h (Reach.refl z')
  rwa [mul_one] at this

theorem Reach.trans {m m' : Mark} {z z₁ z₂ : Z} (h : Reach f m z z₁) (h' : Reach f m' z₁ z₂) :
    Reach f (m * m') z z₂ :=
  Reach.proof_trans h h'

theorem Reach.tail {m m' : Mark} {z z₁ z₂ : Z} (h : Reach f m z z₁)
    (hr : (m', Sum.inr z₂) ∈ (f z₁).ex) : Reach f (m * m') z z₂ :=
  h.trans (Reach.single hr)

theorem SilAt.unfold {d : E} {z : Z} (h : SilAt lab f d z) :
    lab d z ∧ ∃ m z', (m, Sum.inr z') ∈ (f z).ex ∧ m.moved = false ∧ SilAt lab f d z' :=
  SilAt.proof_unfold h

theorem SilAt.of_round {d : E} {z z' : Z} {m : Mark} (hl : lab d z)
    (hr : (m, Sum.inr z') ∈ (f z).ex) (hm : m.moved = false) (h : SilAt lab f d z') :
    SilAt lab f d z :=
  SilAt.proof_of_round hl hr hm h

theorem InfM.unfold {z : Z} (h : InfM f z) :
    ∃ m z', Reach f m z z' ∧ m.marked = true ∧ InfM f z' :=
  InfM.proof_unfold h

theorem InfM.of_reach {m : Mark} {z z₁ : Z} (hr : Reach f m z z₁) (h : InfM f z₁) : InfM f z :=
  InfM.proof_of_reach hr h

/-- An infinite run has a first round. -/
theorem InfM.unfold_round {z : Z} (h : InfM f z) :
    ∃ m z', (m, Sum.inr z') ∈ (f z).ex ∧ InfM f z' :=
  InfM.proof_unfold_round h

/-! ### From one loop to another, along a function of the loop states -/

variable {g : Z' → Obs E (Y' ⊕ Z')} {lab' : E → Z' → Prop} {t : Z' → Z}

theorem Reach.map (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {m : Mark} {z z' : Z'} (hr : Reach g m z z') : Reach f m (t z) (t z') :=
  Reach.proof_map h hr

theorem Reach.comap
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {m : Mark} {z : Z'} {w : Z} (hr : Reach f m (t z) w) : ∃ z', w = t z' ∧ Reach g m z z' :=
  Reach.proof_comap h hr

theorem SilAt.map (hl : ∀ d z, lab' d z → lab d (t z))
    (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {d : E} {z : Z'} (hs : SilAt lab' g d z) : SilAt lab f d (t z) :=
  SilAt.proof_map hl h hs

theorem SilAt.comap (hl : ∀ d z, lab d (t z) → lab' d z)
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {d : E} {z : Z'} (hs : SilAt lab f d (t z)) : SilAt lab' g d z :=
  SilAt.proof_comap hl h hs

theorem InfM.map (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {z : Z'} (hs : InfM g z) : InfM f (t z) :=
  InfM.proof_map h hs

theorem InfM.comap
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {z : Z'} (hs : InfM f (t z)) : InfM g z :=
  InfM.proof_comap h hs

end Rounds

end Obs

end SSA.Seg
