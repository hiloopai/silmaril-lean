module

public import Silmaril.SSA.SSANesting.Defs

/-! Proofs of Krishnaswami's ordinary SSA nesting claims, §3.6. -/

public section

namespace SSA.Ord.Flow.Proofs

variable {B X Y : Type} {F : Flow B X Y} {D : B → Option B}
  {p q n : Option B} {b : B} {l : List (Option B)}

/-- FV satisfies the backwards dataflow equation. -/
theorem live_fixed (F : Flow B X Y) : F.transfer F.live = F.live := by
  funext n
  ext x
  constructor
  · rintro ⟨hx | ⟨i, he, hx⟩, hk⟩
    · exact .here hx hk
    · exact .back he hx hk
  · intro hx
    cases hx with
    | here hu hk => exact ⟨.inl hu, hk⟩
    | back he hi hk => exact ⟨.inr ⟨_, he, hi⟩, hk⟩

/-- FV is the least pre-fixed point, including on cycles. -/
theorem live_least {V : Option B → Set X} (h : ∀ n, F.transfer V n ⊆ V n) :
    ∀ n, F.live n ⊆ V n := by
  intro n x hx
  induction hx with
  | here hu hk => exact h _ ⟨.inl hu, hk⟩
  | back he _ hk ih => exact h _ ⟨.inr ⟨_, he, ih⟩, hk⟩

/-- Exactly the extra naming convention used for the scope premise of (N2). -/
theorem fresh_iff_use_live : F.UseFresh ↔ ∀ n, F.use n ⊆ F.live n := by
  refine ⟨fun h n x hx => .here hx (h n x hx), ?_⟩
  intro h n x hx
  rw [← live_fixed F] at h
  exact (h n hx).2

/-- Nothing nests main if only inputs are live there. -/
theorem not_nests_main (h : F.live none ⊆ F.inp) : ¬ F.Nests p none := by
  intro hn
  obtain ⟨_, _, x, hb, hx⟩ := Relation.TransGen.tail'_iff.mp hn
  exact F.inp_disj (h hx) hb

/-- (P) Propagate a nesting requirement backwards until reaching its binder. -/
theorem nests_edge (hn : F.Nests p (some b)) (he : F.edge q b) (hne : q ≠ p) :
    F.Nests p q := by
  obtain ⟨r, hr, x, hb, hx⟩ := Relation.TransGen.tail'_iff.mp hn
  by_cases hqr : q = r
  · subst r
    rcases hr.cases_tail with h | ⟨s, hs, hsq⟩
    · exact (hne h).elim
    · exact .tail' hs hsq
  · exact .tail' hr ⟨x, hb, .back he hx (fun hq => hqr (F.bound_disj hq hb))⟩

/-- (P) Paths are stored end first. The endpoint itself may equal p. -/
theorem nests_path (hl : F.Path q n l) (hn : F.Nests p n) (hp : p ∉ l.tail) :
    F.Nests p q := by
  induction hl with
  | nil => exact hn
  | snoc prev he ih =>
    exact ih (nests_edge hn he (fun eq => hp (eq ▸ prev.end_mem)))
      (fun h => hp (List.mem_of_mem_tail h))

/-- (N-dom) The nester occurs before the end on every path from main. -/
theorem nests_mem_tail (h : F.live none ⊆ F.inp) (hn : F.Nests p n)
    (hl : F.Path none n l) : p ∈ l.tail := by
  by_contra hp
  exact not_nests_main h (nests_path hl hn hp)

/-- (N-dom) Strict dominance needs reachability, but no acyclicity hypothesis. -/
theorem nests_sdom (h : F.live none ⊆ F.inp) (hr : F.Reach n) (hn : F.Nests p n) :
    F.SDom p n := by
  refine ⟨fun _ hl => List.mem_of_mem_tail (nests_mem_tail h hn hl), ?_⟩
  rintro rfl
  obtain ⟨l, hl, hp⟩ := hr.first
  exact hp (nests_mem_tail h hn hl)

/-- A reachable block cannot depend on a binding in an unreachable block. -/
theorem reach_nester (h : F.live none ⊆ F.inp) (hr : F.Reach n) (hn : F.Nests p n) :
    F.Reach p := by
  obtain ⟨l, hl⟩ := hr
  exact hl.reach_of_mem (List.mem_of_mem_tail (nests_mem_tail h hn hl))

/-- (N1) Lexical scope contains all names live on entry. -/
theorem live_scope (h : F.IsDer D) : ∀ n, F.live n ⊆ F.scope D n := by
  apply live_least
  rintro n x ⟨hu | ⟨i, he, hx | ⟨a, ha, hb⟩⟩, hk⟩
  · exact h.scope n hu
  · exact .inl hx
  · have han := Anc.trans ha (h.edge he)
    exact .inr ⟨a, han.sanc_of_ne (fun eq => hk (eq ▸ hb)), hb⟩

/-- (N1) Every nester is a strict ancestor in every derivation. -/
theorem nests_sanc (h : F.IsDer D) (hn : F.Nests p n) : SAnc D p n := by
  have direct : ∀ {a m}, F.DirectNest a m → SAnc D a m := by
    rintro a m ⟨x, hb, hx⟩
    rcases live_scope h m hx with hi | ⟨a', ha, hb'⟩
    · exact (F.inp_disj hi hb).elim
    · exact F.bound_disj hb' hb ▸ ha
  induction hn with
  | single hd => exact direct hd
  | tail _ hd ih => exact ih.trans (direct hd)

/-- (N1) A derivation enforces local freshness as well as (N), even for dead blocks. -/
theorem nesting_of_isDer (h : F.IsDer D) : F.UseFresh ∧ F.Nesting := by
  refine ⟨?_, fun n hn => h.rooted.sanc_irrefl n (nests_sanc h hn), ?_, ?_, ?_⟩
  · intro n x hx hb
    rcases h.scope n hx with hi | ⟨a, ha, hb'⟩
    · exact F.inp_disj hi hb
    · exact h.rooted.sanc_ne ha (F.bound_disj hb' hb)
  · intro x hx
    rcases live_scope h none hx with hi | ⟨a, ha, _⟩
    · exact hi
    · exact ha.elim
  · intro n x hx
    exact (h.scope n hx).imp_right fun ⟨a, _, hb⟩ => ⟨a, hb⟩
  · intro n y hy
    exact (h.jump n hy).imp_right fun ⟨b, hb, _⟩ => ⟨b, hb⟩

/-- (N2) Walk backwards to the first of the two nesters, allowing repeated nodes. -/
theorem nests_total (h : F.live none ⊆ F.inp) (hr : F.Reach n)
    (hp : F.Nests p n) (hq : F.Nests q n) (hne : p ≠ q) :
    F.Nests p q ∨ F.Nests q p := by
  obtain ⟨l, hl⟩ := hr
  induction hl with
  | nil => exact (not_nests_main h hp).elim
  | @snoc j i l prev he ih =>
    by_cases hjp : j = p
    · exact .inr (hjp ▸ nests_edge hq he (hjp.trans_ne hne))
    by_cases hjq : j = q
    · exact .inl (hjq ▸ nests_edge hp he hjp)
    exact ih (nests_edge hp he hjp) (nests_edge hq he hjq)

/-- (N2) The last nester encountered on any entry path is the closest. -/
theorem exists_nestParent (hr : F.Reach (some b)) : ∃ p, F.IsNestParent p b := by
  obtain ⟨l, hl⟩ := hr
  suffices ∀ n l, F.Path none n l →
      (∀ q, F.Nests q (some b) → q = n ∨ F.Nests q n) → ∃ p, F.IsNestParent p b from
    this _ l hl (fun _ h => .inr h)
  intro n l hl
  induction hl with
  | nil => exact fun h => ⟨none, .inl rfl, h⟩
  | @snoc j i l _ he ih =>
    intro h
    by_cases hi : F.Nests (some i) (some b)
    · exact ⟨some i, .inr hi, h⟩
    apply ih
    intro q hq
    by_cases eq : q = j
    · exact .inl eq
    exact .inr (nests_edge ((h q hq).resolve_left (fun e => hi (e ▸ hq))) he (Ne.symm eq))

/-- The closest nester (or main) is independent of the path. -/
theorem nestParent_unique (h : F.live none ⊆ F.inp) (hr : F.Reach (some b))
    (hp : F.IsNestParent p b) (hq : F.IsNestParent q b) : p = q := by
  by_contra ne
  rcases hp.1 with rfl | hpn <;> rcases hq.1 with rfl | hqn
  · exact ne rfl
  · exact not_nests_main h ((hp.2 q hqn).resolve_left (Ne.symm ne))
  · exact not_nests_main h ((hq.2 p hpn).resolve_left ne)
  · have cycle := ((hq.2 p hpn).resolve_left ne).trans ((hp.2 q hqn).resolve_left (Ne.symm ne))
    exact (nests_sdom h (reach_nester h hr hpn) cycle).2 rfl

theorem nestingTree_parent (hr : F.Reach (some b)) : F.IsNestParent (F.nestingTree b) b := by
  exact Classical.epsilon_spec (exists_nestParent hr)

/-- (N2) Following closest nesters ends at main. -/
theorem nestingTree_rooted (h : F.live none ⊆ F.inp) (hr : ∀ b, F.Reach (some b)) :
    Rooted F.nestingTree := by
  apply rooted_of_sdom hr
  intro b
  rcases (nestingTree_parent (hr b)).1 with eq | hn
  · rw [eq]
    exact sdom_main b
  · exact nests_sdom h (hr b) hn

/-- (N2) Exact ancestry, including the root exception for a nester-free block. -/
theorem sanc_nestingTree_iff (h : F.live none ⊆ F.inp) (hr : ∀ b, F.Reach (some b)) :
    SAnc F.nestingTree p (some b) ↔ p = none ∨ F.Nests p (some b) := by
  have root := nestingTree_rooted h hr
  have key : ∀ n, Anc F.nestingTree none n →
      (Anc F.nestingTree p n ↔ p = none ∨ p = n ∨ F.Nests p n) := by
    intro n ha
    induction ha with
    | refl =>
      refine ⟨fun e => .inl e.eq_main, ?_⟩
      rintro (rfl | rfl | hn)
      · exact .refl _
      · exact .refl _
      · exact (not_nests_main h hn).elim
    | @step i _ ih =>
      have hi := nestingTree_parent (hr i)
      constructor
      · intro ha
        rcases ha.eq_or_sanc with eq | hs
        · exact .inr (.inl eq)
        rcases ih.mp hs with eq | eq | hn
        · exact .inl eq
        · exact (eq ▸ hi.1).imp_right Or.inr
        rcases hi.1 with eq | hn'
        · exact (not_nests_main h (eq ▸ hn)).elim
        · exact .inr (.inr (hn.trans hn'))
      · rintro (rfl | rfl | hn)
        · exact root i
        · exact .refl _
        · exact .step (ih.mpr (.inr (hi.2 p hn)))
  constructor
  · intro hs
    exact ((key _ (root b)).mp hs.anc).imp_right fun e => e.resolve_left (root.sanc_ne hs)
  · rintro (rfl | hn)
    · exact root.anc_main _
    · exact ((key _ (root b)).mpr (.inr (.inr hn))).sanc_of_ne (nests_sdom h (hr b) hn).2

/-- (N2) Check both premises of dom for the canonical parent function. -/
theorem nestingTree_isDer (hf : F.UseFresh) (h : F.Nesting) (hr : ∀ b, F.Reach (some b)) :
    F.IsDer F.nestingTree := by
  have root := nestingTree_rooted h.entry hr
  have ancestor : ∀ {p n}, F.Nests p n → SAnc F.nestingTree p n := by
    intro p n hn
    cases n with
    | none => exact (not_nests_main h.entry hn).elim
    | some b => exact (sanc_nestingTree_iff h.entry hr).mpr (.inr hn)
  refine ⟨root, ?_, ?_⟩
  · intro n x hx
    rcases h.consistent.var n x hx with hi | ⟨p, hb⟩
    · exact .inl hi
    · exact .inr ⟨p, ancestor (.single ⟨x, hb, .here hx (hf n x hx)⟩), hb⟩
  · intro j y hy
    rcases h.consistent.label j y hy with he | ⟨b, rfl⟩
    · exact .inl he
    refine .inr ⟨b, rfl, ?_⟩
    rcases (nestingTree_parent (hr b)).1 with eq | hn
    · rw [eq]
      exact root.anc_main j
    by_cases eq : j = F.nestingTree b
    · exact eq ▸ Anc.refl _
    · exact (ancestor (nests_edge hn hy eq)).anc

/-- (N3) For reachable programs, resolution and entry liveness suffice for (N). -/
theorem nesting_iff (hr : ∀ b, F.Reach (some b)) :
    F.Nesting ↔ F.live none ⊆ F.inp ∧ F.Consistent := by
  refine ⟨fun h => ⟨h.entry, h.consistent⟩, fun ⟨h, hc⟩ => ⟨?_, h, hc⟩⟩
  rintro (_ | b) hn
  · exact not_nests_main h hn
  · exact (nests_sdom h (hr b) hn).2 rfl

/-- (N4) Both bounds apply to every derivation, even on unreachable blocks. -/
theorem ancestry_bounds (h : F.IsDer D) :
    ((p = none ∨ F.Nests p (some b)) → SAnc D p (some b)) ∧
      (SAnc D p (some b) → F.SDom p (some b)) := by
  refine ⟨?_, h.sanc_sdom⟩
  rintro (rfl | hn)
  · exact h.rooted.anc_main _
  · exact nests_sanc h hn

/-- (N4) The least and greatest trees both realize dom, with the claimed exact bounds. -/
theorem canonical_derivations [Finite B] (hf : F.UseFresh) (h : F.Nesting)
    (hr : ∀ b, F.Reach (some b)) :
    F.Derives F.nestingTree ∧
      (∀ p b, SAnc F.nestingTree p (some b) ↔ p = none ∨ F.Nests p (some b)) ∧
      ∃ T, F.Derives T ∧ (∀ b, F.IsIdom (T b) b) ∧
        ∀ p b, SAnc T p (some b) ↔ F.SDom p (some b) := by
  have hN := nestingTree_isDer hf h hr
  obtain ⟨T, hT, hd⟩ := hN.exists_domTree hr
  exact ⟨hN.derives, fun _ _ => sanc_nestingTree_iff h.entry hr,
    T, hd.derives, hT, fun _ _ => sanc_domTree_iff hr hT⟩

/-- (N1)–(N3) An external interface admits a derivation exactly under these checks. -/
theorem derives_iff_nesting [Finite B] (hr : ∀ b, F.Reach (some b)) :
    (∃ D, F.Derives D) ↔ F.UseFresh ∧ F.Nesting := by
  exact ⟨fun ⟨_, hd⟩ => nesting_of_isDer hd.isDer,
    fun ⟨hf, hn⟩ => ⟨_, (nestingTree_isDer hf hn hr).derives⟩⟩

/-- (N3) Equivalence with the variable-scope test for strict SSA. On a dead use site
dominance uses the ordinary universal quantification over an empty set of paths. -/
theorem live_iff_use_sdom (hc : F.Consistent) :
    (F.UseFresh ∧ F.live none ⊆ F.inp) ↔
      ∀ n x, x ∈ F.use n → x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p := by
  constructor
  · rintro ⟨hf, he⟩ n x hx
    rcases hc.var n x hx with hi | ⟨p, hb⟩
    · exact .inl hi
    have hn : F.Nests p n := .single ⟨x, hb, .here hx (hf n x hx)⟩
    exact .inr ⟨p, ⟨fun _ hl => List.mem_of_mem_tail (nests_mem_tail he hn hl),
      fun eq => hf n x hx (eq ▸ hb)⟩, hb⟩
  · intro h
    constructor
    · intro n x hx hb
      rcases h n x hx with hi | ⟨p, hs, hb'⟩
      · exact F.inp_disj hi hb
      · exact hs.2 (F.bound_disj hb' hb)
    · let V := fun n => {x | x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p}
      have step : ∀ n, F.transfer V n ⊆ V n := by
        rintro n x ⟨hu | ⟨i, he, hi | ⟨p, hs, hb⟩⟩, hk⟩
        · exact h n x hu
        · exact .inl hi
        · have hd : F.Dom p n := fun l hl =>
            (List.mem_cons.mp (hs.1 _ (hl.snoc he))).resolve_left hs.2
          exact .inr ⟨p, ⟨hd, fun eq => hk (eq ▸ hb)⟩, hb⟩
      intro x hx
      rcases live_least step none hx with hi | ⟨p, hs, _⟩
      · exact hi
      · exact (hs.2 hs.1.eq_main).elim

/-- The flat sibling tree works exactly when no labelled block needs to enclose
another. Main can still provide bindings. This result includes dead blocks. -/
theorem flat_derives_iff [Finite B] :
    F.Derives (fun _ => none) ↔
      F.UseFresh ∧ F.Nesting ∧ ∀ b n, ¬ F.Nests (some b) n := by
  constructor
  · intro hd
    obtain ⟨hf, hn⟩ := nesting_of_isDer hd.isDer
    refine ⟨hf, hn, ?_⟩
    rintro b (_ | i) h
    · exact not_nests_main hn.entry h
    · cases Anc.eq_main (nests_sanc hd.isDer h)
  · rintro ⟨hf, hn, no⟩
    have root : Rooted (fun _ : B => none) := fun _ => .step (.refl _)
    apply IsDer.derives
    refine ⟨root, ?_, ?_⟩
    · intro n x hx
      rcases hn.consistent.var n x hx with hi | ⟨p, hb⟩
      · exact .inl hi
      have nest : F.Nests p n := .single ⟨x, hb, .here hx (hf n x hx)⟩
      cases p with
      | none =>
        cases n with
        | none => exact (hn.irrefl _ nest).elim
        | some i => exact .inr ⟨none, .refl _, hb⟩
      | some b => exact (no b n nest).elim
    · intro n y hy
      exact (hn.consistent.label n y hy).imp_right fun ⟨i, hi⟩ =>
        ⟨i, hi, root.anc_main n⟩

end SSA.Ord.Flow.Proofs
