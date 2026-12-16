module

public import Silmaril.SSA.ExecGhost.Iteration.Defs

/-! # Sequencing and unguarded iteration for Neel Krishnaswami's *ssa-v2* -/

public section

namespace SSA.ExecGhost.Proofs

variable {𝔸 X : Type} {S : ActSig} {p : S.Kind → Kind}
  {R Q : Thread 𝔸 S X → Thread 𝔸 S X → Prop} {t u : Thread 𝔸 S X} {n : ℕ}

theorem stage_mono (h : Stage p R n t u) (f : ∀ c d, R c d → Q c d) :
    Stage p Q n t u := by
  induction h with
  | ready h =>
    cases h with
    | bot => exact .ready .bot
    | ret x => exact .ready (.ret x)
    | node a k l hp hr => exact .ready (.node a k l hp fun b => f _ _ (hr b))
  | observe k v g hp _ ih => exact .observe k v g hp ih
  | spin k v g hp hr => exact .spin k v g hp fun b => f _ _ (hr b)

theorem projects_stage (h : Projects p t u) : Stage p (Projects p) (delay p t u) t u := by
  obtain ⟨R, hr, step⟩ := h
  obtain ⟨n, hn⟩ := step _ _ hr
  have hx := stage_mono hn (Q := Projects p) (fun _ _ h => ⟨R, h, step⟩)
  exact Nat.sInf_mem (s := {i | Stage p (Projects p) i t u}) ⟨n, hx⟩

theorem stage_projects (h : Stage p (Projects p) n t u) : Projects p t u := by
  refine ⟨fun c d => Projects p c d ∨ ∃ i, Stage p (Projects p) i c d, .inr ⟨n, h⟩, ?_⟩
  rintro c d (h | ⟨i, h⟩)
  · exact ⟨_, stage_mono (projects_stage h) fun _ _ => Or.inl⟩
  · exact ⟨i, stage_mono h fun _ _ => Or.inl⟩

theorem projects_cases (h : Projects p t u) :
    Head p (Projects p) t u ∨
    ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
      t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe ∧
      ∀ b, Projects p (f b) u ∧ (delay p (f b) u < delay p t u ∨ u = ⊥) := by
  generalize he : delay p t u = n
  have hl : Stage p (Projects p) n t u := he ▸ projects_stage h
  cases hl with
  | ready hh => exact Or.inl hh
  | observe k v f hp hs =>
    exact Or.inr ⟨k, v, f, rfl, hp, fun b =>
      ⟨stage_projects (hs b), Or.inl (Nat.lt_succ_of_le (Nat.sInf_le (hs b)))⟩⟩
  | spin k v f hp hs => exact Or.inr ⟨k, v, f, rfl, hp, fun b => ⟨hs b, Or.inr rfl⟩⟩

theorem projects_of_erases (h : Erases p t u) : Projects p t u := by
  have go : ∀ n (t u : Thread 𝔸 S X), Layer p (Erases p) n t u → Stage p (Erases p) n t u := by
    intro n t u h
    induction h with
    | ready h => exact .ready h
    | observe k v f hp _ ih => exact .observe k v f hp ih
  exact ⟨Erases p, h, fun _ _ hh => ⟨_, go _ _ _ (erases_layer hh)⟩⟩

private theorem stage_pad (h : Stage p R n t u) (m : ℕ) : Stage p R (n + m) t u := by
  induction h with
  | ready h => exact .ready h
  | spin k v f hp hr => exact .spin k v f hp hr
  | observe k v f hp _ ih =>
    rw [Nat.add_right_comm]
    exact .observe k v f hp ih

private theorem matching_ret {x : X} (h : Projects p (Tree.ret x) u) : u = Tree.ret x := by
  rcases projects_cases h with hh | ⟨_, _, _, e, _⟩
  · exact head_ret hh
  · exact (Tree.ret_ne_node _ _ _ e).elim

variable {Y : Type} {f g : X → Thread 𝔸 S Y}

private theorem bind_bound {P : Thread 𝔸 S Y → Thread 𝔸 S Y → Prop}
    (next : ∀ t u, Projects p t u → P (Tree.bind t f) (Tree.bind u g))
    {m : ℕ} (hs : Stage p (Projects p) n t u) :
    (∀ x, u = Tree.ret x → Stage p P m (f x) (g x)) →
    Stage p P (m + n) (Tree.bind t f) (Tree.bind u g) := by
  induction hs with
  | ready hh =>
    intro hf
    cases hh with
    | ret x => rw [Tree.ret_bind, Tree.ret_bind]; exact stage_pad (hf x rfl) _
    | bot => rw [Tree.bot_bind, Tree.bot_bind]; exact .ready .bot
    | node a k l hp hk =>
      rw [Tree.bind_node, Tree.bind_node]
      exact .ready (.node a _ _ hp fun b => next _ _ (hk b))
  | observe k v l hp _ ih =>
    intro hf
    rw [Tree.bind_node, ← Nat.add_assoc]
    exact .observe k v _ hp fun b => ih b hf
  | spin k v l hp hl =>
    intro _
    rw [Tree.bind_node, Tree.bot_bind]
    exact .spin k v _ hp fun b => by simpa only [Tree.bot_bind] using next _ _ (hl b)

/-- At most one return of the erased head can contribute a second prefix. -/
private theorem bind_stage {P : Thread 𝔸 S Y → Thread 𝔸 S Y → Prop}
    (next : ∀ t u, Projects p t u → P (Tree.bind t f) (Tree.bind u g))
    (h : Projects p t u)
    (finish : ∀ x, u = Tree.ret x → ∃ m, Stage p P m (f x) (g x)) :
    ∃ m, Stage p P m (Tree.bind t f) (Tree.bind u g) := by
  have common : ∃ m, ∀ x, u = Tree.ret x → Stage p P m (f x) (g x) := by
    by_cases hr : ∃ x, u = Tree.ret x
    · obtain ⟨x, hx⟩ := hr
      obtain ⟨m, hm⟩ := finish _ hx
      exact ⟨m, fun y hy => Tree.ret_inj (hx.symm.trans hy) ▸ hm⟩
    · exact ⟨0, fun x hx => (hr ⟨x, hx⟩).elim⟩
  obtain ⟨m, hm⟩ := common
  exact ⟨_, bind_bound next (projects_stage h) hm⟩

theorem projects_bind (h : Projects p t u) (hk : ∀ x, Projects p (f x) (g x)) :
    Projects p (Tree.bind t f) (Tree.bind u g) := by
  let P (a b : Thread 𝔸 S Y) := Projects p a b ∨
    ∃ t u, Projects p t u ∧ a = Tree.bind t f ∧ b = Tree.bind u g
  have next : ∀ t u, Projects p t u → P (Tree.bind t f) (Tree.bind u g) :=
    fun t u h => .inr ⟨t, u, h, rfl, rfl⟩
  have lift : ∀ a b, Projects p a b → ∃ n, Stage p P n a b :=
    fun _ _ h => ⟨_, stage_mono (projects_stage h) fun _ _ => Or.inl⟩
  refine ⟨P, next _ _ h, ?_⟩
  rintro _ _ (h | ⟨_, _, h, rfl, rfl⟩)
  · exact lift _ _ h
  · exact bind_stage next h fun x _ => lift _ _ (hk x)

variable {a b : X → Thread 𝔸 S (Y ⊕ X)}

private theorem silent_match (h : ∀ x, Projects p (a x) (b x)) {x z : X}
    (hs : Tree.Silent a x z) : Tree.Silent b x z := by
  induction hs with
  | refl => exact .refl _
  | step e _ ih => exact .step (matching_ret (e ▸ h _)) ih

/-- The least solution of an unguarded system respects projection.
A silent back edge needs no productivity or termination premise. -/
theorem projects_dagger (h : ∀ x, Projects p (a x) (b x)) (x : X) :
    Projects p (Tree.dagger a x) (Tree.dagger b x) := by
  let f := Sum.elim Tree.ret (Tree.dagger a)
  let g := Sum.elim Tree.ret (Tree.dagger b)
  let P (t u : Thread 𝔸 S Y) := ∃ c d, Projects p c d ∧ t = Tree.bind c f ∧ u = Tree.bind d g
  have next : ∀ c d, Projects p c d → P (Tree.bind c f) (Tree.bind d g) :=
    fun c d h => ⟨c, d, h, rfl, rfl⟩
  have loop : ∀ x, P (Tree.dagger a x) (Tree.dagger b x) :=
    fun x => ⟨_, _, h x, Tree.dagger_fix _ _, Tree.dagger_fix _ _⟩
  let stage x := ∃ n, Stage p P n (Tree.dagger a x) (Tree.dagger b x)
  have advance : ∀ x, (∀ z, b x = Tree.ret (.inr z) → stage z) → stage x := by
    intro x hh
    unfold stage
    rw [Tree.dagger_fix a, Tree.dagger_fix b]
    apply bind_stage next (h x)
    rintro (y | z) e
    · exact ⟨0, .ready (.ret y)⟩
    · exact hh z e
  have productive : ∀ x z, Tree.Silent b x z → (∀ y, b z ≠ Tree.ret (.inr y)) → stage x := by
    intro x z hs
    induction hs with
    | refl => exact fun hv => advance _ fun y e => (hv y e).elim
    | step e _ ih =>
      intro hv
      apply advance
      intro y hy
      exact Sum.inr.inj (Tree.ret_inj (e.symm.trans hy)) ▸ ih hv
  have all : ∀ x, stage x := by
    intro x
    by_cases hb : Tree.dagger b x = ⊥
    · by_cases ha : Tree.dagger a x = ⊥
      · unfold stage
        rw [ha, hb]
        exact ⟨0, .ready .bot⟩
      obtain ⟨z, hs, hv, eq⟩ := Tree.dagger_ne_bot ha
      have hh := Tree.dagger_of_silent (silent_match h hs)
      unfold stage
      rw [eq, hh, Tree.dagger_fix a, Tree.dagger_fix b]
      have eb : Tree.bind (b z) g = ⊥ := (Tree.dagger_fix b z).symm.trans (hh.symm.trans hb)
      generalize e : a z = t
      rcases projects_cases (e ▸ h z) with hd | ⟨k, v, l, rfl, hp, hl⟩
      · apply bind_stage next (e ▸ h z)
        rintro (y | i) ey
        · exact ⟨0, .ready (.ret y)⟩
        · exact (hv i (e.trans (head_ret (ey ▸ head_flip hd)))).elim
      · change ∃ n, Stage p P n _ (Tree.bind (b z) g)
        rw [Tree.bind_node, eb]
        exact ⟨0, .spin _ _ _ hp fun q => eb ▸ next _ _ (hl q).1⟩
    · obtain ⟨z, hs, hv, _⟩ := Tree.dagger_ne_bot hb
      exact productive x z hs hv
  refine ⟨P, loop x, ?_⟩
  rintro _ _ ⟨c, d, hc, rfl, rfl⟩
  apply bind_stage next hc
  rintro (y | z) _
  · exact ⟨0, .ready (.ret y)⟩
  · exact all z

theorem delay_bot (h : Projects p t ⊥) : delay p t ⊥ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  rcases projects_cases h with hh | ⟨k, v, f, rfl, hp, hf⟩
  · exact Stage.ready hh
  · exact Stage.spin k v f hp fun b => (hf b).1

variable {Z : Type} {q : Z → Prop} {c : Z → Thread 𝔸 S X}

theorem uniform_projects (h : Uniform p q c u) (i : Z) (hi : q i) : Projects p (c i) u := by
  obtain ⟨_, h⟩ := h
  exact stage_projects (h i hi)

private theorem uniform_finish {d : Z → X → Thread 𝔸 S Y}
    (h : Uniform p q c u) (hk : ∀ i, q i → ∀ x, Projects p (d i x) (g x))
    (hr : ∀ x, u = Tree.ret x → Uniform p q (fun i => d i x) (g x)) :
    Uniform p q (fun i => Tree.bind (c i) (d i)) (Tree.bind u g) := by
  obtain ⟨n, hn⟩ := h
  have common : ∃ m, ∀ x, u = Tree.ret x → ∀ i, q i → Stage p (Projects p) m (d i x) (g x) := by
    by_cases e : ∃ x, u = Tree.ret x
    · obtain ⟨x, hx⟩ := e
      obtain ⟨m, hm⟩ := hr x hx
      exact ⟨m, fun y hy => Tree.ret_inj (hx.symm.trans hy) ▸ hm⟩
    · exact ⟨0, fun x hx => (e ⟨x, hx⟩).elim⟩
  obtain ⟨m, hm⟩ := common
  exact ⟨m + n, fun i hi => bind_bound (fun _ _ ht => projects_bind ht (hk i hi))
    (hn i hi) (fun x hx => hm x hx i hi)⟩

theorem uniform_bind {d : Z → X → Thread 𝔸 S Y}
    (h : Uniform p q c u) (hk : ∀ x, Uniform p q (fun i => d i x) (g x)) :
    Uniform p q (fun i => Tree.bind (c i) (d i)) (Tree.bind u g) := by
  exact uniform_finish h (fun i hi x => uniform_projects (hk x) i hi) (fun x _ => hk x)

/-- A productive target has a single finite sequence of silent back
edges. Its prefix bound is therefore uniform in the hidden environment. -/
theorem uniform_dagger {d : Z → X → Thread 𝔸 S (Y ⊕ X)}
    (h : ∀ x, Uniform p q (fun i => d i x) (b x)) (x : X) :
    Uniform p q (fun i => Tree.dagger (d i) x) (Tree.dagger b x) := by
  have loop (i : Z) (hi : q i) (y : X) : Projects p (Tree.dagger (d i) y) (Tree.dagger b y) :=
    projects_dagger (fun z => uniform_projects (h z) i hi) y
  let U y := Uniform p q (fun i => Tree.dagger (d i) y) (Tree.dagger b y)
  have advance : ∀ y, (∀ z, b y = Tree.ret (.inr z) → U z) → U y := by
    intro y hr
    have e : (fun i => Tree.dagger (d i) y) =
        fun i => Tree.bind (d i y) (Sum.elim Tree.ret (Tree.dagger (d i))) :=
      funext fun i => Tree.dagger_fix _ _
    unfold U
    rw [e, Tree.dagger_fix b]
    apply uniform_finish (h y)
    · rintro i hi (r | z)
      · exact stage_projects (n := 0) (.ready (.ret r))
      · exact loop i hi z
    · rintro (r | z) he
      · exact ⟨0, fun _ _ => .ready (.ret r)⟩
      · exact hr z he
  by_cases he : Tree.dagger b x = ⊥
  · rw [he]
    refine ⟨0, fun i hi => ?_⟩
    have hs := he ▸ loop i hi x
    rw [← delay_bot hs]
    exact projects_stage hs
  · obtain ⟨z, trace, last, _⟩ := Tree.dagger_ne_bot he
    suffices ∀ y z, Tree.Silent b y z → (∀ k, b z ≠ Tree.ret (.inr k)) → U y from
      this _ _ trace last
    intro y z trace
    induction trace with
    | refl => exact fun hv => advance _ fun k e => (hv k e).elim
    | step e _ ih =>
      intro hv
      apply advance
      intro k hk
      exact Sum.inr.inj (Tree.ret_inj (e.symm.trans hk)) ▸ ih hv

end SSA.ExecGhost.Proofs
