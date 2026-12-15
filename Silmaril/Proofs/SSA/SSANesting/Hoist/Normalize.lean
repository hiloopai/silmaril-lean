module

public import Silmaril.SSA.SSANesting.Hoist.Defs

/-! Hoist safety, termination and canonical normal form, following Neel Krishnaswami's (H1). -/

public section

namespace SSA.Ord.Flow.Proofs

variable {B X Y : Type} {F : Flow B X Y} {D T : B → Option B} {b c : B} {p n : Option B}

private theorem fixed_b (h : F.IsDer D) : b ∉ F.movable D b :=
  fun hc => h.rooted.sanc_ne (sanc_par b) hc.1

private theorem moved (hc : c ∈ F.movable D b) : F.hoistAt D b c = D b := by
  simp only [hoistAt, ite_eq_left hc]

private theorem stayed (hc : c ∉ F.movable D b) : F.hoistAt D b c = D c := by
  simp only [hoistAt, ite_eq_right hc]

/-- The only ancestor a moved subtree can lose is b itself. -/
private theorem losses (h : F.IsDer D) (ha : Anc D p n) :
    Anc (F.hoistAt D b) p n ∨
      (p = some b ∧ ∃ c ∈ F.movable D b, Anc (F.hoistAt D b) (some c) n) := by
  induction ha with
  | refl => exact .inl (.refl _)
  | @step i _ ih =>
    by_cases hi : i ∈ F.movable D b
    · by_cases hp : p = some b
      · exact .inr ⟨hp, i, hi, .refl _⟩
      have ha := ih.resolve_right (fun h => hp h.1)
      rw [hi.1] at ha
      have hs : Anc (F.hoistAt D b) p (F.hoistAt D b b) := ha.sanc_of_ne hp
      rw [stayed (fixed_b h), ← moved hi] at hs
      exact .inl (.step hs)
    · rw [← stayed hi] at ih
      rcases ih with ha | ⟨hp, c, hc, ha⟩
      · exact .inl (.step ha)
      · exact .inr ⟨hp, c, hc, .step ha⟩

/-- The inverse is exactly Krishnaswami's sink, including its jump condition. -/
theorem hoist_inverse (h : F.IsDer D) (hc : (F.movable D b).Nonempty) :
    F.IsSink (F.hoistAt D b) D (D b) b (F.movable D b) := by
  refine ⟨hc, stayed (fixed_b h), fixed_b h, fun _ hi => moved hi,
    fun _ hi => hi.1, fun _ hi => (stayed hi).symm, ?_⟩
  intro i hi j he
  have ha := h.edge he
  rw [hi.1] at ha
  exact (losses h ha).imp_right And.right

/-- (H1) No node of a moved subtree needs b's bindings or a child that stays behind. -/
theorem hoist_safe (h : F.IsDer D) (hc : c ∈ F.movable D b)
    (ha : Anc D (some c) n) (hr : F.Reach n) :
    ¬ F.Nests (some b) n ∧ (∀ x ∈ F.bound (some b), x ∉ F.live n) ∧
      ∀ i, D i = some b → i ∉ F.movable D b → ¬ F.edge n i := by
  have hbc : SAnc D (some b) (some c) := hc.1 ▸ sanc_par (par := D) c
  have hn : ¬ F.Nests (some b) n := by
    intro hn
    obtain ⟨l, hl⟩ := hr
    obtain ⟨l', hl', hsub⟩ := h.path_below hl ha
    apply hc.2
    apply nests_path hl' hn
    intro hb
    exact h.rooted.sanc_irrefl _ (hbc.trans_anc (hsub _ (List.mem_of_mem_tail hb)))
  refine ⟨hn, fun x hb hx => hn (.single ⟨x, hb, hx⟩), ?_⟩
  intro i hi hstay he
  have hbi : F.Nests (some b) (some i) := by
    by_contra e
    exact hstay ⟨hi, e⟩
  exact hn (nests_edge hbi he (Ne.symm (h.rooted.sanc_ne (hbc.trans_anc ha))))

/-- Every step preserves the premises of dom. -/
theorem hoist_isDer (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) (ht : F.Hoist D T) :
    F.IsDer T := by
  obtain ⟨b, hc, rfl⟩ := ht
  have hs := hoist_inverse h hc
  have reach : ∀ n, F.Reach n := fun n => by
    cases n with
    | none => exact reach_main
    | some i => exact hr i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hs.anc_iff.mp (h.rooted i)).resolve_right (fun e => by cases e.1)
  · intro n x hx
    rcases h.scope n hx with hx | ⟨p, hp, hb⟩
    · exact .inl hx
    rcases hs.anc_iff.mp hp.anc with ha | ⟨rfl, c, hc, ha⟩
    · exact .inr ⟨p, ha.sanc_of_ne (h.rooted.sanc_ne hp), hb⟩
    · have hk := (hoist_safe h hc (hs.anc ha) (reach n)).2.1 x hb
      exact (hk (.here hx ((nesting_of_isDer h).1 n x hx))).elim
  · intro j y hy
    rcases h.jump j hy with he | ⟨i, rfl, ha⟩
    · exact .inl he
    refine .inr ⟨i, rfl, ?_⟩
    by_cases hi : i ∈ F.movable D b
    · rw [moved hi]
      rw [hi.1] at ha
      have hp := (sanc_par (par := D) b).anc.trans ha
      exact (hs.anc_iff.mp hp).resolve_right (fun e => h.rooted.sanc_ne (sanc_par b) e.1)
    · rw [stayed hi]
      rcases hs.anc_iff.mp ha with ha | ⟨eq, c, hc, ha⟩
      · exact ha
      · exact ((hoist_safe h hc (hs.anc ha) (reach j)).2.2 i eq hi hy).elim

/-- (H1) A tree is in normal form exactly when every non-main parent nests its child. -/
theorem hoist_normal_iff (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) :
    (¬ ∃ T, F.Hoist D T) ↔ D = F.nestingTree := by
  have he := (nesting_of_isDer h).2.entry
  constructor
  · intro no
    funext i
    apply nestParent_unique he (hr i) _ (nestingTree_parent (hr i))
    cases eq : D i with
    | none =>
      refine ⟨.inl rfl, fun q hq => .inl ?_⟩
      have ha : Anc D q (D i) := nests_sanc h hq
      rw [eq] at ha
      exact ha.eq_main
    | some b =>
      have hn : F.Nests (some b) (some i) := by
        by_contra hn
        exact no ⟨_, b, ⟨i, eq, hn⟩, rfl⟩
      refine ⟨.inr hn, fun q hq => ?_⟩
      by_cases ne : q = some b
      · exact .inl ne
      rcases nests_total he (hr i) hq hn ne with hqb | hbq
      · exact .inr hqb
      have ha : Anc D q (D i) := nests_sanc h hq
      rw [eq] at ha
      exact (h.rooted.sanc_irrefl _ ((nests_sanc h hbq).trans_anc ha)).elim
  · rintro rfl ⟨_, b, ⟨c, eq, hn⟩, _⟩
    have hp := (nestingTree_parent (hr c)).1
    rw [eq] at hp
    exact hn (hp.resolve_left (by simp))

/-- (H1) Every nonempty hoist strictly decreases the sum of depths. -/
theorem hoist_decreases [Finite B] (hr : ∀ i, F.Reach (some i))
    (h : F.IsDer D) (ht : F.Hoist D T) : depthSum T < depthSum D := by
  have h' := hoist_isDer hr h ht
  obtain ⟨b, hc, rfl⟩ := ht
  have hs := hoist_inverse h hc
  unfold depthSum
  refine Set.ncard_lt_ncard
    ⟨fun p hp => hs.sanc (x := p.1) (n := some p.2) hp, fun hsub => ?_⟩ (Set.toFinite _)
  obtain ⟨c, hc⟩ := hc
  exact hs.not_sanc h'.rooted hc (hsub (a := (some b, c)) (hs.sanc_new hc))

/-- (H1) Every derivation reaches the nesting tree by finitely many prescribed hoists. -/
theorem hoist_nestingTree [Finite B] (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) :
    Relation.ReflTransGen F.Hoist D F.nestingTree := by
  generalize hk : depthSum D = k
  induction k using Nat.strong_induction_on generalizing D with
  | _ k ih =>
    by_cases ht : ∃ T, F.Hoist D T
    · obtain ⟨T, ht⟩ := ht
      exact .head ht (ih _ (hk ▸ hoist_decreases hr h ht) (hoist_isDer hr h ht) rfl)
    · rw [(hoist_normal_iff hr h).mp ht]

/-- Reverse a hoist sequence so the existing (H2) proof applies step by step. -/
theorem sinks_of_hoists (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D)
    (ht : Relation.ReflTransGen F.Hoist D T) : Relation.ReflTransGen F.Sink T D := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head ht _ ih =>
    have hs := ih (hoist_isDer hr h ht)
    obtain ⟨b, hc, rfl⟩ := ht
    exact hs.tail ⟨_, b, _, hoist_inverse h hc⟩

end SSA.Ord.Flow.Proofs
