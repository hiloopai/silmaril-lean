module

public import Silmaril.SSA.Krishnaswami.Ord.Sink.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Sink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

variable {F}

theorem Anc.proof_eq_or_child {D : B → Option B} {a p : Option B} (h : Anc D a p) :
    a = p ∨ ∃ b, D b = a ∧ Anc D (some b) p := by
  induction h with
  | refl => exact .inl rfl
  | @step m _ ih =>
    rcases ih with h | ⟨b, hb, hbm⟩
    · exact .inr ⟨m, h.symm, .refl _⟩
    · exact .inr ⟨b, hb, .step hbm⟩

theorem Path.proof_append {x n : Option B} {l₁ l₂ : List (Option B)} (h₁ : F.Path none x l₁)
    (h₂ : F.Path x n l₂) : ∃ l, F.Path none n l ∧ ∀ y ∈ l, y ∈ l₁ ∨ y ∈ l₂ := by
  induction h₂ with
  | nil => exact ⟨l₁, h₁, fun y hy => .inl hy⟩
  | @snoc j i l₂ _ he ih =>
    obtain ⟨l, hl, hsub⟩ := ih
    refine ⟨_, hl.snoc he, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr (by simp)
    · exact (hsub y hy).imp_right (List.mem_cons_of_mem _)

theorem IsDer.proof_path_below {D : B → Option B} (hD : F.IsDer D) {n : Option B}
    {l : List (Option B)} (hl : F.Path none n l) :
    ∀ {x : Option B}, Anc D x n → ∃ l', F.Path x n l' ∧ ∀ y ∈ l', Anc D x y := by
  induction hl with
  | nil =>
    intro x hx
    obtain rfl := hx.eq_main
    exact ⟨_, .nil _, fun y hy => by rw [List.mem_singleton.1 hy]; exact .refl _⟩
  | @snoc j i l _ he ih =>
    intro x hx
    rcases hx.eq_or_sanc with rfl | hs
    · exact ⟨_, .nil _, fun y hy => by rw [List.mem_singleton.1 hy]; exact .refl _⟩
    · obtain ⟨l', hl', hsub⟩ := ih (Anc.trans hs (hD.edge he))
      refine ⟨_, hl'.snoc he, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hsub y hy

theorem IsDer.proof_dom_or_anc {D : B → Option B} (hD : F.IsDer D) {x n q : Option B}
    (hn : F.Reach n) (hx : Anc D x n) (hq : F.Dom q n) : F.Dom q x ∨ Anc D x q := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Dom, not_forall] at h1
  obtain ⟨l₁, hl₁, hq₁⟩ := h1
  obtain ⟨l, hl⟩ := hn
  obtain ⟨l₂, hl₂, hsub⟩ := hD.proof_path_below hl hx
  obtain ⟨l₃, hl₃, hsub₃⟩ := hl₁.proof_append hl₂
  rcases hsub₃ q (hq l₃ hl₃) with h | h
  · exact hq₁ h
  · exact h2 (hsub q h)

section IsSink

variable {D D' : B → Option B} {a : Option B} {b : B} {C : Set B}

theorem IsSink.proof_anc_par (h : F.IsSink D D' a b C) (m : B) : Anc D' (D m) (D' m) := by
  by_cases hm : m ∈ C
  · rw [h.new_mem m hm, h.par_mem m hm]
    have hb : D' b = a := (h.new_not_mem b h.not_mem).trans h.par_b
    exact .step (hb ▸ .refl _)
  · rw [h.new_not_mem m hm]
    exact .refl _

theorem IsSink.proof_anc (h : F.IsSink D D' a b C) {x n : Option B} (hx : Anc D x n) : Anc D' x n := by
  induction hx with
  | refl => exact .refl _
  | @step m _ ih => exact .step (ih.trans (h.proof_anc_par m))

theorem IsSink.proof_sanc (h : F.IsSink D D' a b C) {x n : Option B} (hx : SAnc D x n) :
    SAnc D' x n := by
  cases n with
  | none => exact hx
  | some m =>
    have hx' : Anc D x (D m) := hx
    exact (h.proof_anc hx').trans (h.proof_anc_par m)

theorem IsSink.proof_sanc_new (h : F.IsSink D D' a b C) {c : B} (hc : c ∈ C) :
    SAnc D' (some b) (some c) := by
  show Anc D' (some b) (D' c)
  rw [h.new_mem c hc]
  exact .refl _

theorem IsSink.proof_not_sanc (h : F.IsSink D D' a b C) (hroot : Rooted D) {c : B} (hc : c ∈ C) :
    ¬ SAnc D (some b) (some c) := by
  intro hs
  have h1 : Anc D (some b) (D c) := hs
  rw [h.par_mem c hc, ← h.par_b] at h1
  exact hroot.sanc_irrefl (some b) h1

theorem IsSink.proof_anc_iff (h : F.IsSink D D' a b C) {x n : Option B} :
    Anc D' x n ↔ Anc D x n ∨ (x = some b ∧ ∃ c ∈ C, Anc D (some c) n) := by
  constructor
  · intro hx
    induction hx with
    | refl => exact .inl (.refl _)
    | @step m _ ih =>
      by_cases hm : m ∈ C
      · rw [h.new_mem m hm] at ih
        rcases ih with ih | ⟨rfl, -⟩
        · rcases ih.eq_or_sanc with rfl | hs
          · exact .inr ⟨rfl, m, hm, .refl _⟩
          · have hs' : Anc D x (D b) := hs
            rw [h.par_b, ← h.par_mem m hm] at hs'
            exact .inl (.step hs')
        · exact .inr ⟨rfl, m, hm, .refl _⟩
      · rw [h.new_not_mem m hm] at ih
        rcases ih with ih | ⟨rfl, c, hc, hcm⟩
        · exact .inl (.step ih)
        · exact .inr ⟨rfl, c, hc, .step hcm⟩
  · rintro (hx | ⟨rfl, c, hc, hcn⟩)
    · exact h.proof_anc hx
    · exact (h.proof_sanc_new hc).anc.trans (h.proof_anc hcn)

theorem IsSink.proof_isDer (h : F.IsSink D D' a b C) (hD : F.IsDer D) : F.IsDer D' := by
  refine ⟨fun m => h.proof_anc (hD.rooted m), fun n x hx => ?_, fun n y hy => ?_⟩
  · rcases hD.scope n hx with hx | ⟨p, hp, hxp⟩
    · exact .inl hx
    · exact .inr ⟨p, h.proof_sanc hp, hxp⟩
  · rcases hD.jump n hy with hy' | ⟨c, rfl, hc⟩
    · exact .inl hy'
    · refine .inr ⟨c, rfl, ?_⟩
      by_cases hcC : c ∈ C
      · rw [h.new_mem c hcC]
        rcases h.jump c hcC n hy with hb | ⟨c', hc', hj⟩
        · exact h.proof_anc hb
        · exact (h.proof_sanc_new hc').anc.trans (h.proof_anc hj)
      · rw [h.new_not_mem c hcC]
        exact h.proof_anc hc

end IsSink

theorem IsDer.proof_exists_sink {D T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hD : F.IsDer D) (hT : ∀ b, F.IsIdom (T b) b) (hne : D ≠ T) : ∃ D', F.Sink D D' := by
  classical
  have hreach' : ∀ n : Option B, F.Reach n := fun n => by
    cases n with
    | none => exact reach_main
    | some b => exact hreach b
  obtain ⟨c₀, hc₀⟩ : ∃ c, D c ≠ T c := Function.ne_iff.1 hne
  have ha : F.SDom (D c₀) (some c₀) := hD.sanc_sdom (sanc_par (par := D) c₀)
  have hat : F.SDom (D c₀) (T c₀) := ⟨(hT c₀).2 _ ha, hc₀⟩
  have htc : F.SDom (T c₀) (some c₀) := (hT c₀).1
  -- the immediate dominator of `c₀` is below its parent
  have hsub : Anc D (D c₀) (T c₀) := by
    rcases hD.proof_dom_or_anc (hreach' _) (sanc_par (par := D) c₀).anc htc.1 with h | h
    · exact absurd rfl (hat.dom_trans h (hreach' _)).2
    · exact h
  obtain ⟨b, hb, hbt⟩ := hsub.proof_eq_or_child.resolve_left hc₀
  have hbc : F.SDom (some b) (some c₀) := by
    refine ⟨(hD.anc_dom hbt).trans htc.1, fun hbc => ?_⟩
    have hdom : F.Dom (some b) (T c₀) := hD.anc_dom hbt
    rw [hbc] at hdom
    exact (htc.dom_trans hdom (hreach' _)).2 rfl
  have hab : F.SDom (D c₀) (some b) := by
    have hs : SAnc D (D b) (some b) := sanc_par b
    rw [hb] at hs
    exact hD.sanc_sdom hs
  refine ⟨fun x => if D x = D c₀ ∧ F.SDom (some b) (some x) then some b else D x, D c₀, b,
    {c | D c = D c₀ ∧ F.SDom (some b) (some c)}, ⟨c₀, rfl, hbc⟩, hb, fun h => h.2.2 rfl,
    fun c hc => hc.1, fun c hc => ?_, fun x hx => ?_, ?_⟩
  · have hc' : D c = D c₀ ∧ F.SDom (some b) (some c) := hc
    simp [hc'.1, hc'.2]
  · have hx' : ¬ (D x = D c₀ ∧ F.SDom (some b) (some x)) := hx
    simp [hx']
  rintro c ⟨hca, hbc'⟩ j he
  -- `b` dominates the source of an edge to a block that it strictly dominates
  have hbj : F.Dom (some b) j := fun l hl =>
    (List.mem_cons.1 (hbc'.1 _ (hl.snoc he))).resolve_left hbc'.2
  have haj : Anc D (D c₀) j := hca ▸ hD.edge he
  have hne' : D c₀ ≠ j := by
    rintro rfl
    exact (hab.dom_trans hbj (hreach' _)).2 rfl
  obtain ⟨c', hc', hcj⟩ := haj.proof_eq_or_child.resolve_left hne'
  by_cases hcb : c' = b
  · exact .inl (hcb ▸ hcj)
  · refine .inr ⟨c', ⟨hc', ?_, fun h => hcb (Option.some.inj h).symm⟩, hcj⟩
    rcases hD.proof_dom_or_anc (hreach' j) hcj hbj with h | h
    · exact h
    · -- `b` is not below its sibling `c'`
      rcases h.eq_or_sanc with h | h
      · exact absurd (Option.some.inj h) hcb
      · have h1 : Anc D (some c') (D b) := h
        rw [hb, ← hc'] at h1
        exact absurd h1 (hD.rooted.sanc_irrefl (some c'))

theorem IsDer.proof_sink_domTree [Finite B] {D T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hD : F.IsDer D) (hT : ∀ b, F.IsIdom (T b) b) : Relation.ReflTransGen F.Sink D T := by
  generalize hk : Set.ncard {p : B × B | ¬ SAnc D (some p.1) (some p.2)} = k
  induction k using Nat.strong_induction_on generalizing D with
  | _ k ih =>
    by_cases hDT : D = T
    · rw [hDT]
    · obtain ⟨D', a, b, C, hs⟩ := hD.proof_exists_sink hreach hT hDT
      refine .head ⟨a, b, C, hs⟩ (ih _ ?_ (hs.proof_isDer hD) rfl)
      rw [← hk]
      refine Set.ncard_lt_ncard ⟨fun p hp h => hp (hs.proof_sanc h), fun hsub => ?_⟩ (Set.toFinite _)
      obtain ⟨c, hc⟩ := hs.nonempty
      exact hsub (a := (b, c)) (hs.proof_not_sanc hD.rooted hc) (hs.proof_sanc_new hc)

end Flow

end SSA.Ord
