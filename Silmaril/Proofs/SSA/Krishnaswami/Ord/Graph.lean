module

public import Silmaril.SSA.Krishnaswami.Ord.Graph.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Graph.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

variable {F}

theorem Path.proof_pre {a n p : Option B} {l : List (Option B)} (h : F.Path a n l) (hp : p ∈ l.tail) :
    ∃ l', F.Path a p l' ∧ l'.length < l.length ∧ ∀ x ∈ l', x ∈ l.tail := by
  induction h with
  | nil => simp at hp
  | @snoc j i l hl he ih =>
    simp only [List.tail_cons] at hp ⊢
    obtain ⟨t, rfl⟩ := hl.eq_cons
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨_, hl, by simp, fun x hx => hx⟩
    · obtain ⟨l', hl', hlen, hsub⟩ := ih hp'
      exact ⟨l', hl', by simp at hlen ⊢; omega,
        fun x hx => List.mem_cons_of_mem _ (by simpa using hsub x hx)⟩

theorem Path.proof_mem_tail {a n p : Option B} {l : List (Option B)} (h : F.Path a n l) (hp : p ∈ l)
    (hne : p ≠ n) : p ∈ l.tail := by
  obtain ⟨t, rfl⟩ := h.eq_cons
  rcases List.mem_cons.1 hp with rfl | hp'
  · exact absurd rfl hne
  · simpa using hp'

theorem Path.proof_reach_of_mem {n p : Option B} {l : List (Option B)} (h : F.Path none n l)
    (hp : p ∈ l) : F.Reach p := by
  by_cases hne : p = n
  · exact hne ▸ ⟨l, h⟩
  · obtain ⟨l', hl', -, -⟩ := h.proof_pre (h.proof_mem_tail hp hne)
    exact ⟨l', hl'⟩

theorem proof_reach_main : F.Reach none := ⟨_, .nil none⟩

theorem Reach.proof_first {n : Option B} (h : F.Reach n) : ∃ l, F.Path none n l ∧ n ∉ l.tail := by
  obtain ⟨l, hl⟩ := h
  generalize hk : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    by_cases hn : n ∈ l.tail
    · obtain ⟨l', hl', hlen, -⟩ := hl.proof_pre hn
      exact ih _ (hk ▸ hlen) l' hl' rfl
    · exact ⟨l, hl, hn⟩

theorem proof_dom_refl (n : Option B) : F.Dom n n := fun _ h => h.end_mem

theorem proof_dom_main (n : Option B) : F.Dom none n := fun _ h => h.start_mem

theorem Dom.proof_eq_main {p : Option B} (h : F.Dom p none) : p = none := by
  simpa using h _ (.nil none)

theorem proof_sdom_main (b : B) : F.SDom none (some b) := ⟨proof_dom_main _, by simp⟩

theorem Dom.proof_trans {p q r : Option B} (hpq : F.Dom p q) (hqr : F.Dom q r) : F.Dom p r := by
  intro l hl
  by_cases hq : q = r
  · exact (hq ▸ hpq) l hl
  · obtain ⟨l', hl', -, hsub⟩ := hl.proof_pre (hl.proof_mem_tail (hqr l hl) hq)
    exact List.mem_of_mem_tail (hsub _ (hpq l' hl'))

theorem SDom.proof_shorter {p n : Option B} (h : F.SDom p n) {l : List (Option B)}
    (hl : F.Path none n l) : ∃ l', F.Path none p l' ∧ l'.length < l.length :=
  let ⟨l', hl', hlen, _⟩ := hl.proof_pre (hl.proof_mem_tail (h.1 l hl) h.2)
  ⟨l', hl', hlen⟩

theorem SDom.proof_dom_trans {p q r : Option B} (hpq : F.SDom p q) (hqr : F.Dom q r)
    (hr : F.Reach r) : F.SDom p r := by
  refine ⟨hpq.1.proof_trans hqr, ?_⟩
  rintro rfl
  -- `p` and `q` dominate each other and differ: descend on the length of a path to `p`
  obtain ⟨l, hl⟩ := hr
  have key : ∀ k, ∀ l : List (Option B), l.length ≤ k → F.Path none p l → False := by
    intro k
    induction k with
    | zero =>
      intro l hk hl
      obtain ⟨t, rfl⟩ := hl.eq_cons
      simp at hk
    | succ k ih =>
      intro l hk hl
      obtain ⟨l₁, hl₁, hlen₁, hsub₁⟩ := hl.proof_pre (hl.proof_mem_tail (hqr l hl) (Ne.symm hpq.2))
      obtain ⟨l₂, hl₂, hlen₂⟩ := hpq.proof_shorter hl₁
      exact ih l₂ (by omega) hl₂
  exact key _ l le_rfl hl

theorem proof_dom_total {p q b : Option B} (hb : F.Reach b) (hp : F.Dom p b) (hq : F.Dom q b) :
    F.Dom p q ∨ F.Dom q p := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Dom, not_forall] at h1 h2
  obtain ⟨l₁, hl₁, hp₁⟩ := h1
  obtain ⟨l₂, hl₂, hq₂⟩ := h2
  have key : ∀ n l, F.Path none n l →
      (∃ l', F.Path none n l' ∧ p ∉ l') ∨ (∃ l', F.Path none n l' ∧ q ∉ l') := by
    intro n l hl
    induction hl with
    | nil =>
      refine .inl ⟨_, .nil none, ?_⟩
      intro hmem
      rw [List.mem_singleton] at hmem
      exact hp₁ (hmem ▸ hl₁.start_mem)
    | @snoc j i l hl he ih =>
      rcases ih with ⟨l', hl', hp'⟩ | ⟨l', hl', hq'⟩
      · by_cases hi : some i = p
        · exact .inr ⟨l₂, hi ▸ hl₂, hq₂⟩
        · exact .inl ⟨_, hl'.snoc he, by
            intro hmem
            rcases List.mem_cons.1 hmem with h | h
            · exact hi h.symm
            · exact hp' h⟩
      · by_cases hi : some i = q
        · exact .inl ⟨l₁, hi ▸ hl₁, hp₁⟩
        · exact .inr ⟨_, hl'.snoc he, by
            intro hmem
            rcases List.mem_cons.1 hmem with h | h
            · exact hi h.symm
            · exact hq' h⟩
  obtain ⟨l, hl⟩ := hb
  rcases key b l hl with ⟨l', hl', h'⟩ | ⟨l', hl', h'⟩
  · exact h' (hp l' hl')
  · exact h' (hq l' hl')

section Tree

variable (par : B → Option B)

variable {par}

theorem Anc.proof_trans {a m n : Option B} (h₁ : Anc par a m) (h₂ : Anc par m n) : Anc par a n := by
  induction h₂ with
  | refl => exact h₁
  | step _ ih => exact .step ih

theorem Anc.proof_eq_or_sanc {a n : Option B} (h : Anc par a n) : a = n ∨ SAnc par a n := by
  cases h with
  | refl => exact .inl rfl
  | step h => exact .inr h

theorem Anc.proof_eq_main {a : Option B} (h : Anc par a none) : a = none := by
  cases h; rfl

theorem SAnc.proof_anc {a n : Option B} (h : SAnc par a n) : Anc par a n := by
  cases n with
  | none => exact h.elim
  | some b => exact .step h

theorem Anc.proof_trans_sanc {a m n : Option B} (h₁ : Anc par a m) (h₂ : SAnc par m n) :
    SAnc par a n := by
  cases n with
  | none => exact h₂.elim
  | some b => exact Anc.proof_trans h₁ h₂

theorem SAnc.proof_trans {a m n : Option B} (h₁ : SAnc par a m) (h₂ : SAnc par m n) : SAnc par a n :=
  h₁.proof_anc.proof_trans_sanc h₂

theorem proof_sanc_par (b : B) : SAnc par (par b) (some b) := Anc.refl _

theorem Rooted.proof_anc_main (h : Rooted par) (n : Option B) : Anc par none n := by
  cases n with
  | none => exact .refl _
  | some b => exact h b

theorem Rooted.proof_sanc_irrefl (h : Rooted par) (n : Option B) : ¬ SAnc par n n := by
  have key : ∀ a m : Option B, Anc par a m → a = none →
      ∀ b : B, Anc par (some b) m → ¬ SAnc par (some b) (some b) := by
    intro a m hm
    induction hm with
    | refl =>
      rintro rfl b hb
      exact absurd hb.proof_eq_main (by simp)
    | @step c _ ih =>
      intro ha b hb hbb
      rcases hb.proof_eq_or_sanc with hbc | hbc
      · obtain rfl : b = c := Option.some.inj hbc
        exact ih ha b hbb hbb
      · exact ih ha b hbc hbb
  cases n with
  | none => exact id
  | some b => exact key _ _ (h b) rfl b (.refl _)

theorem Rooted.proof_sanc_ne (h : Rooted par) {a n : Option B} (ha : SAnc par a n) : a ≠ n := by
  rintro rfl
  exact h.proof_sanc_irrefl _ ha

end Tree

section Dom

variable (F) (par : B → Option B)

variable {F par}

theorem Scoped.proof_mono {n : Option B} {Γ Γ' : Set X} {K K' : Set Y} (h : F.Scoped par n Γ K)
    (hΓ : Γ ⊆ Γ') (hK : K ⊆ K') : F.Scoped par n Γ' K' := by
  induction h generalizing Γ' K' with
  | dom hu hj _ ih =>
    exact .dom (hu.trans hΓ) (hj.trans (Set.union_subset_union_left _ hK)) fun b hb =>
      ih b hb (Set.union_subset_union_left _ hΓ) (Set.union_subset_union_left _ hK)

theorem IsDer.proof_edge (h : F.IsDer par) {j : Option B} {i : B} (he : F.edge j i) :
    Anc par (par i) j := by
  rcases h.jump j he with hx | ⟨c, hc, hanc⟩
  · exact absurd hx (F.lab_exit i)
  · exact F.lab_inj hc ▸ hanc

theorem Derives.proof_isDer (h : F.Derives par) : F.IsDer par := by
  obtain ⟨hroot, hsc⟩ := h
  have key : ∀ a n : Option B, Anc par a n → a = none →
      ∃ Γ K, F.Scoped par n Γ K ∧ Γ ⊆ F.scope par n ∧
        K ⊆ {y | y ∈ F.exit ∨ ∃ c, F.lab c = y ∧ SAnc par (par c) n} := by
    intro a n hn
    induction hn with
    | refl =>
      rintro rfl
      exact ⟨_, _, hsc, fun x hx => .inl hx, fun y hy => .inl hy⟩
    | @step b _ ih =>
      intro ha
      obtain ⟨Γ, K, hs, hΓ, hK⟩ := ih ha
      cases hs with
      | dom _ _ hch =>
        refine ⟨_, _, hch b rfl, ?_, ?_⟩
        · rintro x (hx | hx)
          · rcases hΓ hx with hx | ⟨a', ha', hx⟩
            · exact .inl hx
            · exact .inr ⟨a', ha'.proof_anc, hx⟩
          · exact .inr ⟨par b, .refl _, hx⟩
        · rintro y (hy | ⟨c, hc, rfl⟩)
          · rcases hK hy with hy | ⟨c, hc, hy⟩
            · exact .inl hy
            · exact .inr ⟨c, hc, hy.proof_anc⟩
          · exact .inr ⟨c, rfl, hc ▸ Anc.refl _⟩
  refine ⟨hroot, fun n => ?_, fun n => ?_⟩
  · obtain ⟨Γ, K, hs, hΓ, -⟩ := key _ n (hroot.proof_anc_main n) rfl
    cases hs with
    | dom hu _ _ => exact hu.trans hΓ
  · obtain ⟨Γ, K, hs, -, hK⟩ := key _ n (hroot.proof_anc_main n) rfl
    cases hs with
    | dom _ hj _ =>
      intro y hy
      rcases hj hy with hy | ⟨c, hc, rfl⟩
      · rcases hK hy with hy | ⟨c, hc, hy⟩
        · exact .inl hy
        · exact .inr ⟨c, hc, hy.proof_anc⟩
      · exact .inr ⟨c, rfl, hc ▸ Anc.refl _⟩

theorem IsDer.proof_derives [Finite B] (h : F.IsDer par) : F.Derives par := by
  refine ⟨h.rooted, ?_⟩
  have wf : WellFounded fun m n : Option B => SAnc par n m :=
    haveI : IsTrans (Option B) fun m n => SAnc par n m := ⟨fun _ _ _ h₁ h₂ => h₂.proof_trans h₁⟩
    haveI : Std.Irrefl fun m n : Option B => SAnc par n m := ⟨h.rooted.proof_sanc_irrefl⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ n : Option B, ∀ Γ K, F.scope par n ⊆ Γ →
      {y | y ∈ F.exit ∨ ∃ c, F.lab c = y ∧ SAnc par (par c) n} ⊆ K → F.Scoped par n Γ K := by
    intro n
    induction n using wf.induction with
    | _ n ih =>
      intro Γ K hΓ hK
      refine .dom ((h.scope n).trans hΓ) ?_ ?_
      · intro y hy
        rcases h.jump n hy with hy | ⟨c, hc, hanc⟩
        · exact .inl (hK (.inl hy))
        · rcases hanc.proof_eq_or_sanc with he | hs
          · exact .inr ⟨c, he, hc⟩
          · exact .inl (hK (.inr ⟨c, hc, hs⟩))
      · rintro b rfl
        refine ih (some b) (proof_sanc_par b) _ _ ?_ ?_
        · rintro x (hx | ⟨a, ha, hx⟩)
          · exact .inl (hΓ (.inl hx))
          · rcases Anc.proof_eq_or_sanc ha with rfl | hs
            · exact .inr hx
            · exact .inl (hΓ (.inr ⟨a, hs, hx⟩))
        · rintro y (hy | ⟨c, hc, hanc⟩)
          · exact .inl (hK (.inl hy))
          · rcases Anc.proof_eq_or_sanc hanc with he | hs
            · exact .inr ⟨c, he, hc⟩
            · exact .inl (hK (.inr ⟨c, hc, hs⟩))
  refine key none _ _ ?_ ?_
  · rintro x (hx | ⟨a, ha, -⟩)
    · exact hx
    · exact ha.elim
  · rintro y (hy | ⟨c, -, hc⟩)
    · exact hy
    · exact hc.elim

theorem IsDer.proof_anc_mem_path (h : F.IsDer par) {n : Option B} {l : List (Option B)}
    (hl : F.Path none n l) : ∀ {a : Option B}, Anc par a n → a ∈ l := by
  induction hl with
  | nil =>
    intro a ha
    simp [ha.proof_eq_main]
  | @snoc j i l _ he ih =>
    intro a ha
    rcases ha.proof_eq_or_sanc with rfl | hs
    · simp
    · exact List.mem_cons_of_mem _ (ih (Anc.proof_trans hs (h.proof_edge he)))

theorem IsDer.proof_anc_dom (h : F.IsDer par) {a n : Option B} (ha : Anc par a n) : F.Dom a n :=
  fun _ hl => h.proof_anc_mem_path hl ha

theorem IsDer.proof_sanc_sdom (h : F.IsDer par) {a n : Option B} (ha : SAnc par a n) : F.SDom a n :=
  ⟨h.proof_anc_dom ha.proof_anc, h.rooted.proof_sanc_ne ha⟩

theorem IsDer.proof_use_sdom (h : F.IsDer par) {n : Option B} {x : X} (hx : x ∈ F.use n) :
    x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p :=
  (h.scope n hx).imp_right fun ⟨a, ha, hxa⟩ => ⟨a, h.proof_sanc_sdom ha, hxa⟩

theorem proof_exists_idom [Finite B] {b : B} (hb : F.Reach (some b)) : ∃ p, F.IsIdom p b := by
  classical
  obtain ⟨p, hp, hmax⟩ := exists_max_nat {p | F.SDom p (some b)}
    (fun p => Set.ncard {d | F.Dom d p}) ⟨none, proof_sdom_main b⟩
  refine ⟨p, hp, fun q hq => ?_⟩
  rcases proof_dom_total hb hp.1 hq.1 with hpq | hqp
  · have hsub : {d | F.Dom d p} ⊆ {d | F.Dom d q} := fun d hd => Dom.proof_trans hd hpq
    have heq := Set.eq_of_subset_of_ncard_le hsub (hmax q hq) (Set.toFinite _)
    have : q ∈ {d | F.Dom d p} := heq ▸ proof_dom_refl q
    exact this
  · exact hqp

theorem proof_rooted_of_sdom {T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hT : ∀ b, F.SDom (T b) (some b)) : Rooted T := by
  have key : ∀ k, ∀ (n : Option B) (l : List (Option B)), l.length ≤ k → F.Path none n l →
      Anc T none n := by
    intro k
    induction k with
    | zero =>
      intro n l hk hl
      obtain ⟨t, rfl⟩ := hl.eq_cons
      simp at hk
    | succ k ih =>
      intro n l hk hl
      cases n with
      | none => exact .refl _
      | some b =>
        obtain ⟨l', hl', hlen⟩ := (hT b).proof_shorter hl
        exact .step (ih _ l' (by omega) hl')
  intro b
  obtain ⟨l, hl⟩ := hreach b
  exact key _ _ l le_rfl hl

theorem proof_sanc_of_sdom {T : B → Option B} (hT : ∀ b, F.IsIdom (T b) b) {d n : Option B}
    (hn : F.Reach n) (hd : F.SDom d n) : SAnc T d n := by
  have key : ∀ k, ∀ (n : Option B) (l : List (Option B)), l.length ≤ k → F.Path none n l →
      ∀ d, F.SDom d n → SAnc T d n := by
    intro k
    induction k with
    | zero =>
      intro n l hk hl
      obtain ⟨t, rfl⟩ := hl.eq_cons
      simp at hk
    | succ k ih =>
      intro n l hk hl d hd
      cases n with
      | none => exact absurd hd.1.proof_eq_main hd.2
      | some b =>
        by_cases hdp : d = T b
        · exact hdp ▸ Anc.refl _
        · obtain ⟨l', hl', hlen⟩ := (hT b).1.proof_shorter hl
          exact (ih _ l' (by omega) hl' d ⟨(hT b).2 d hd, hdp⟩).proof_anc
  obtain ⟨l, hl⟩ := hn
  exact key _ _ l le_rfl hl d hd

theorem IsDer.proof_domTree {D T : B → Option B} (hreach : ∀ b, F.Reach (some b)) (hD : F.IsDer D)
    (hT : ∀ b, F.IsIdom (T b) b) : F.IsDer T := by
  have hreach' : ∀ n : Option B, F.Reach n := fun n => by
    cases n with
    | none => exact proof_reach_main
    | some b => exact hreach b
  have hroot : Rooted T := proof_rooted_of_sdom hreach fun b => (hT b).1
  refine ⟨hroot, fun n x hx => ?_, fun j y hy => ?_⟩
  · rcases hD.proof_use_sdom hx with hx | ⟨p, hp, hxp⟩
    · exact .inl hx
    · exact .inr ⟨p, proof_sanc_of_sdom hT (hreach' n) hp, hxp⟩
  · rcases hD.jump j hy with hy | ⟨i, rfl, -⟩
    · exact .inl hy
    · refine .inr ⟨i, rfl, ?_⟩
      -- the immediate dominator of `i` is on every path to `j` followed by the edge
      have hdom : F.Dom (T i) j := fun l hl =>
        ((List.mem_cons.1 ((hT i).1.1 _ (hl.snoc hy))).resolve_left (hT i).1.2)
      by_cases he : T i = j
      · exact he ▸ Anc.refl _
      · exact (proof_sanc_of_sdom hT (hreach' j) ⟨hdom, he⟩).proof_anc

theorem proof_sdom_of_sanc {T : B → Option B} (hT : ∀ b, F.SDom (T b) (some b)) {a : Option B} {b : B}
    (hb : F.Reach (some b)) (h : SAnc T a (some b)) : F.SDom a (some b) := by
  have hdom : ∀ {a n : Option B}, Anc T a n → F.Dom a n := by
    intro a n h
    induction h with
    | refl => exact proof_dom_refl _
    | step _ ih => exact ih.proof_trans (hT _).1
  have ha : F.Dom a (T b) := hdom h
  refine ⟨ha.proof_trans (hT b).1, ?_⟩
  rintro rfl
  obtain ⟨l, hl⟩ := hb
  exact (SDom.proof_dom_trans (hT b) ha (hl.proof_reach_of_mem ((hT b).1 _ hl))).2 rfl

end Dom

section Comap

variable {B' : Type}

variable {ι : B' → B} {hι : Function.Injective ι}

theorem Path.proof_comap (hrange : ∀ b, F.Reach (some b) → ∃ b', ι b' = b) {n : Option B}
    {l : List (Option B)} (h : F.Path none n l) :
    ∃ n' l', (F.comap ι hι).Path none n' l' ∧ n'.map ι = n := by
  induction h with
  | nil => exact ⟨none, _, .nil none, rfl⟩
  | @snoc j i l hl he ih =>
    obtain ⟨j', l', hl', rfl⟩ := ih
    obtain ⟨i', rfl⟩ := hrange i ⟨_, hl.snoc he⟩
    exact ⟨some i', _, hl'.snoc he, rfl⟩

theorem proof_reach_comap (hrange : ∀ b, F.Reach (some b) ↔ ∃ b', ι b' = b) (b' : B') :
    (F.comap ι hι).Reach (some b') := by
  obtain ⟨l, hl⟩ := (hrange (ι b')).2 ⟨b', rfl⟩
  obtain ⟨n', l', hl', hn'⟩ := hl.proof_comap (hι := hι) fun b hb => (hrange b).1 hb
  cases n' with
  | none => simp at hn'
  | some c =>
    obtain rfl : c = b' := hι (Option.some.inj hn')
    exact ⟨l', hl'⟩

end Comap

end Flow

end SSA.Ord
