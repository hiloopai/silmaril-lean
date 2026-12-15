module

public import Silmaril.SSA.Krishnaswami.Seg.Base.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Base.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

theorem proof_ext' {A B : Obs E X} (h1 : ∀ m x, (m, x) ∈ A.ex ↔ (m, x) ∈ B.ex)
    (h2 : ∀ d, d ∈ A.dead ↔ d ∈ B.dead) (h3 : A.inf ↔ B.inf) : A = B := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨b1, b2, b3⟩ := B
  obtain rfl : a1 = b1 := Set.ext fun ⟨m, x⟩ => h1 m x
  obtain rfl : a2 = b2 := Set.ext h2
  obtain rfl : a3 = b3 := propext h3
  rfl

@[local simp] theorem proof_mem_ret_ex {m : Mark} {x y : X} :
    (m, y) ∈ (ret x : Obs E X).ex ↔ m = 1 ∧ y = x :=
  ⟨fun h => Prod.mk.inj h, fun ⟨a, b⟩ => by rw [a, b]; rfl⟩

@[local simp] theorem proof_ret_dead (x : X) : (ret x : Obs E X).dead = ∅ := rfl

@[local simp] theorem proof_ret_inf (x : X) : (ret x : Obs E X).inf ↔ False := Iff.rfl

@[local simp] theorem proof_map_dead (A : Obs E X) (t : X → Y) : (map t A).dead = A.dead := rfl

@[local simp] theorem proof_map_inf (A : Obs E X) (t : X → Y) : (map t A).inf ↔ A.inf := Iff.rfl

theorem proof_ret_bind (x : X) (f : X → Obs E Y) : bind (ret x) f = f x := by
  refine proof_ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, x', m₂, h1, h2, rfl⟩
      obtain ⟨rfl, rfl⟩ := proof_mem_ret_ex.1 h1
      simpa using h2
    · exact fun h => ⟨1, x, m, proof_mem_ret_ex.2 ⟨rfl, rfl⟩, h, (one_mul m).symm⟩
  · constructor
    · rintro (h | ⟨m₁, x', h1, h2⟩)
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := proof_mem_ret_ex.1 h1
        exact h2
    · exact fun h => Or.inr ⟨1, x, proof_mem_ret_ex.2 ⟨rfl, rfl⟩, h⟩
  · constructor
    · rintro (h | ⟨m₁, x', h1, h2⟩)
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := proof_mem_ret_ex.1 h1
        exact h2
    · exact fun h => Or.inr ⟨1, x, proof_mem_ret_ex.2 ⟨rfl, rfl⟩, h⟩

theorem proof_bind_ret (A : Obs E X) : bind A ret = A := by
  refine proof_ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, x', m₂, h1, h2, rfl⟩
      obtain ⟨rfl, rfl⟩ := proof_mem_ret_ex.1 h2
      simpa using h1
    · exact fun h => ⟨m, y, 1, h, proof_mem_ret_ex.2 ⟨rfl, rfl⟩, (mul_one m).symm⟩
  · constructor
    · rintro (h | ⟨m₁, x', -, h2⟩)
      · exact h
      · exact h2.elim
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨m₁, x', -, h2⟩)
      · exact h
      · exact h2.elim
    · exact fun h => Or.inl h

theorem proof_bind_assoc (A : Obs E X) (f : X → Obs E Y) (g : Y → Obs E Z) :
    bind (bind A f) g = bind A fun x => bind (f x) g := by
  refine proof_ext' (fun m z => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨_, y, m₂, ⟨a, x, b, ha, hb, rfl⟩, hg, rfl⟩
      exact ⟨a, x, b * m₂, ha, ⟨b, y, m₂, hb, hg, rfl⟩, mul_assoc a b m₂⟩
    · rintro ⟨a, x, _, ha, ⟨b, y, m₂, hb, hg, rfl⟩, rfl⟩
      exact ⟨a * b, y, m₂, ⟨a, x, b, ha, hb, rfl⟩, hg, (mul_assoc a b m₂).symm⟩
  · constructor
    · rintro ((h | ⟨a, x, ha, h⟩) | ⟨_, y, ⟨a, x, b, ha, hb, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, x, ha, Or.inl h⟩
      · exact Or.inr ⟨a, x, ha, Or.inr ⟨b, y, hb, h⟩⟩
    · rintro (h | ⟨a, x, ha, h | ⟨b, y, hb, h⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, x, ha, h⟩)
      · exact Or.inr ⟨a * b, y, ⟨a, x, b, ha, hb, rfl⟩, h⟩
  · constructor
    · rintro ((h | ⟨a, x, ha, h⟩) | ⟨_, y, ⟨a, x, b, ha, hb, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, x, ha, Or.inl h⟩
      · exact Or.inr ⟨a, x, ha, Or.inr ⟨b, y, hb, h⟩⟩
    · rintro (h | ⟨a, x, ha, h | ⟨b, y, hb, h⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, x, ha, h⟩)
      · exact Or.inr ⟨a * b, y, ⟨a, x, b, ha, hb, rfl⟩, h⟩

theorem proof_bind_ret_eq_map (A : Obs E X) (t : X → Y) : (bind A fun x => ret (t x)) = map t A := by
  refine proof_ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, x, m₂, h1, h2, rfl⟩
      obtain ⟨rfl, rfl⟩ := proof_mem_ret_ex.1 h2
      exact ⟨x, by simpa using h1, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨m, x, 1, h, proof_mem_ret_ex.2 ⟨rfl, rfl⟩, (mul_one m).symm⟩
  · constructor
    · rintro (h | ⟨m₁, x', -, h2⟩)
      · exact h
      · exact h2.elim
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨m₁, x', -, h2⟩)
      · exact h
      · exact h2.elim
    · exact fun h => Or.inl h

theorem proof_map_map (A : Obs E X) (t : X → Y) (t' : Y → Z) : map t' (map t A) = map (fun x => t' (t x)) A := by
  rw [← proof_bind_ret_eq_map, ← proof_bind_ret_eq_map, proof_bind_assoc, ← proof_bind_ret_eq_map]
  congr 1
  funext x
  rw [proof_ret_bind]

theorem proof_map_bind (A : Obs E X) (f : X → Obs E Y) (t : Y → Z) :
    map t (bind A f) = bind A fun x => map t (f x) := by
  rw [← proof_bind_ret_eq_map, proof_bind_assoc]
  congr 1
  funext x
  rw [proof_bind_ret_eq_map]

theorem proof_bind_map (A : Obs E X) (t : X → Y) (f : Y → Obs E Z) :
    bind (map t A) f = bind A fun x => f (t x) := by
  rw [← proof_bind_ret_eq_map, proof_bind_assoc]
  congr 1
  funext x
  rw [proof_ret_bind]

theorem proof_bind_mono {A B : Obs E X} {f g : X → Obs E Y} (h : Le A B) (h' : ∀ x, Le (f x) (g x)) :
    Le (bind A f) (bind B g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, y⟩ ⟨m₁, x, m₂, h1, h2, e⟩
    exact ⟨m₁, x, m₂, h.1 h1, (h' x).1 h2, e⟩
  · rintro d (hd | ⟨m, x, h1, h2⟩)
    · exact Or.inl (h.2.1 hd)
    · exact Or.inr ⟨m, x, h.1 h1, (h' x).2.1 h2⟩
  · rintro (hd | ⟨m, x, h1, h2⟩)
    · exact Or.inl (h.2.2 hd)
    · exact Or.inr ⟨m, x, h.1 h1, (h' x).2.2 h2⟩

section Rounds

variable {Y' : Type*} {Z' : Type*}

variable {lab : E → Z → Prop} {f : Z → Obs E (Y ⊕ Z)}

theorem Reach.proof_trans {m m' : Mark} {z z₁ z₂ : Z} (h : Reach f m z z₁) (h' : Reach f m' z₁ z₂) :
    Reach f (m * m') z z₂ := by
  induction h with
  | refl => rwa [one_mul]
  | head hr _ ih =>
    rw [mul_assoc]
    exact Reach.head hr (ih h')

theorem SilAt.proof_unfold {d : E} {z : Z} (h : SilAt lab f d z) :
    lab d z ∧ ∃ m z', (m, Sum.inr z') ∈ (f z).ex ∧ m.moved = false ∧ SilAt lab f d z' := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨hl, m, z', hr, hm, hI'⟩ := hstep z hI
  exact ⟨hl, m, z', hr, hm, I, hI', hstep⟩

theorem SilAt.proof_of_round {d : E} {z z' : Z} {m : Mark} (hl : lab d z)
    (hr : (m, Sum.inr z') ∈ (f z).ex) (hm : m.moved = false) (h : SilAt lab f d z') :
    SilAt lab f d z := by
  refine ⟨fun v => v = z ∨ SilAt lab f d v, Or.inl rfl, ?_⟩
  rintro v (rfl | hv)
  · exact ⟨hl, m, z', hr, hm, Or.inr h⟩
  · obtain ⟨hl', m', v', hr', hm', hv'⟩ := hv.proof_unfold
    exact ⟨hl', m', v', hr', hm', Or.inr hv'⟩

theorem InfM.proof_unfold {z : Z} (h : InfM f z) :
    ∃ m z', Reach f m z z' ∧ m.marked = true ∧ InfM f z' := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨m, z', hr, hm, hI'⟩ := hstep z hI
  exact ⟨m, z', hr, hm, I, hI', hstep⟩

theorem InfM.proof_of_reach {m : Mark} {z z₁ : Z} (hr : Reach f m z z₁) (h : InfM f z₁) : InfM f z := by
  refine ⟨fun v => (∃ m, Reach f m v z₁) ∨ InfM f v, Or.inl ⟨m, hr⟩, ?_⟩
  rintro v (⟨m', hv⟩ | hv)
  · obtain ⟨m₂, z₂, h1, h2, h3⟩ := h.proof_unfold
    exact ⟨m' * m₂, z₂, hv.proof_trans h1, by simp [h2], Or.inr h3⟩
  · obtain ⟨m₂, z₂, h1, h2, h3⟩ := hv.proof_unfold
    exact ⟨m₂, z₂, h1, h2, Or.inr h3⟩

theorem InfM.proof_unfold_round {z : Z} (h : InfM f z) :
    ∃ m z', (m, Sum.inr z') ∈ (f z).ex ∧ InfM f z' := by
  obtain ⟨m, z', hr, hm, h'⟩ := h.proof_unfold
  cases hr with
  | refl => simp at hm
  | head hr1 hr2 => exact ⟨_, _, hr1, InfM.proof_of_reach hr2 h'⟩

variable {g : Z' → Obs E (Y' ⊕ Z')} {lab' : E → Z' → Prop} {t : Z' → Z}

theorem Reach.proof_map (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {m : Mark} {z z' : Z'} (hr : Reach g m z z') : Reach f m (t z) (t z') := by
  induction hr with
  | refl => exact Reach.refl _
  | head hr _ ih => exact Reach.head (h _ _ _ hr) ih

theorem Reach.proof_comap
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {m : Mark} {z : Z'} {w : Z} (hr : Reach f m (t z) w) : ∃ z', w = t z' ∧ Reach g m z z' := by
  generalize hx : t z = x at hr
  induction hr generalizing z with
  | refl => exact ⟨z, hx.symm, Reach.refl z⟩
  | head hr _ ih =>
    subst hx
    obtain ⟨z₁, rfl, hr₁⟩ := h _ _ _ hr
    obtain ⟨z', e, hr'⟩ := ih rfl
    exact ⟨z', e, Reach.head hr₁ hr'⟩

theorem SilAt.proof_map (hl : ∀ d z, lab' d z → lab d (t z))
    (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {d : E} {z : Z'} (hs : SilAt lab' g d z) : SilAt lab f d (t z) := by
  refine ⟨fun w => ∃ z, w = t z ∧ SilAt lab' g d z, ⟨z, rfl, hs⟩, ?_⟩
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨hl', m, z', hr, hm, hz'⟩ := hz.proof_unfold
  exact ⟨hl d z hl', m, t z', h _ _ _ hr, hm, z', rfl, hz'⟩

theorem SilAt.proof_comap (hl : ∀ d z, lab d (t z) → lab' d z)
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {d : E} {z : Z'} (hs : SilAt lab f d (t z)) : SilAt lab' g d z := by
  refine ⟨fun z => SilAt lab f d (t z), hs, ?_⟩
  intro z hz
  obtain ⟨hl', m, w, hr, hm, hw⟩ := hz.proof_unfold
  obtain ⟨z', rfl, hr'⟩ := h _ _ _ hr
  exact ⟨hl d z hl', m, z', hr', hm, hw⟩

theorem InfM.proof_map (h : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex)
    {z : Z'} (hs : InfM g z) : InfM f (t z) := by
  refine ⟨fun w => ∃ z, w = t z ∧ InfM g z, ⟨z, rfl, hs⟩, ?_⟩
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨m, z', hr, hm, hz'⟩ := hz.proof_unfold
  exact ⟨m, t z', Reach.proof_map h hr, hm, z', rfl, hz'⟩

theorem InfM.proof_comap
    (h : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex → ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex)
    {z : Z'} (hs : InfM f (t z)) : InfM g z := by
  refine ⟨fun z => InfM f (t z), hs, ?_⟩
  intro z hz
  obtain ⟨m, w, hr, hm, hw⟩ := hz.proof_unfold
  obtain ⟨z', rfl, hr'⟩ := Reach.proof_comap h hr
  exact ⟨m, z', hr', hm, hw⟩

end Rounds

end Obs

end SSA.Seg
