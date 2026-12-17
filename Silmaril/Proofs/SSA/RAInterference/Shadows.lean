module

public import Silmaril.Proofs.SSA.RAInterference.Projection

/-! Prepare a noninterfering test history by following a chain of actual downward views. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

def shadow (m : Msg n V) (a : View n) : Msg n V := ⟨m.loc, m.val, middle m, a⟩

structure Shadows (μ S : Mem n V) (a : View n) : Prop where
  valid : ValidMem S
  down : Down S a
  copies : ∀ d ∈ S, Upper μ d
  ceiling : ∀ d ∈ S, d.view ≤ a

variable {S T U : Mem n V}

theorem Shadows.more (h : Shadows μ S a) (sub : μ ⊆ ρ) : Shadows ρ S a :=
  ⟨h.valid, h.down, fun d hd => (h.copies d hd).more sub, h.ceiling⟩

theorem initial (v : ValidMem μ) (ha : Down μ a) : ∃ S, Shadows μ S a := by
  classical
  choose d hd key tm low using ha
  let f := fun i => shadow (d i) a
  let S := Finset.univ.image f
  have hit (i) : f i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have mem {e} (h : e ∈ S) : ∃ i, f i = e := by simpa [S] using h
  have loc (i) : (f i).loc = i := key i
  have time (i) : (f i).time = (d i).time := (congrArg a (key i)).trans (tm i).symm
  have down : Down S a := fun i => ⟨f i, hit i, loc i, (time i).trans (tm i), le_rfl⟩
  obtain ⟨m, _⟩ := v.inhabited
  refine ⟨S, ⟨⟨_, hit m.loc⟩, ?_, ?_, ?_, ?_⟩, down, ?_, ?_⟩
  · intro _ h
    obtain ⟨i, rfl⟩ := mem h
    exact (halves (v.segment _ (hd i))).2.trans_eq (time i).symm
  · intro _ h _ k eq ne
    obtain ⟨i, rfl⟩ := mem h
    obtain ⟨j, rfl⟩ := mem k
    exact (ne (congrArg f ((loc i).symm.trans (eq.trans (loc j))))).elim
  · intro _ h
    obtain ⟨i, rfl⟩ := mem h
    exact down
  · intro e path l hl eq
    have h : e ∈ S := by
      cases path with
      | single edge => exact edge.1
      | tail _ edge => exact edge.2.1
    obtain ⟨i, rfl⟩ := mem h
    obtain ⟨j, rfl⟩ := mem hl
    exact (congrArg a eq.symm).le
  · intro _ h
    obtain ⟨i, rfl⟩ := mem h
    exact ⟨fun j => ⟨d j, hd j, key j, tm j, low j⟩, d i, hd i, rfl, rfl, rfl, time i, low i⟩
  · intro _ h
    obtain ⟨_, rfl⟩ := mem h
    exact le_rfl

theorem Shadows.add (v : ValidMem μ) (h : Shadows μ S a) (hb : Down μ b)
    (hit : m ∈ μ) (gt : a m.loc < m.time) (update : b = Function.update a m.loc m.time) :
    Shadows μ (extend S (shadow m b)) b := by
  let d := shadow m b
  have time : d.time = m.time := by simp [d, shadow, Msg.time, update]
  have lt := halves (v.segment m hit)
  have added : Publishes S a d := by
    apply (publishes_iff h.valid h.down).mpr
    refine ⟨lt.2.trans_eq time.symm, gt.trans_eq time.symm, by rw [time]; exact update, ?_⟩
    intro l hl key
    obtain ⟨_, u, hu, loc, _, _, tm, _⟩ := h.copies l hl
    have low : u.time < m.time := tm.symm.trans_lt
      ((h.ceiling l hl l.loc).trans_lt ((congrArg a key).trans_lt gt))
    have ne : u ≠ m := fun eq => low.ne (congrArg Msg.time eq)
    rcases v.apart u hu m hit (loc.symm.trans key) ne with le | no
    · exact .inl (tm.le.trans (le.trans lt.1.le))
    · exact (low.not_ge (no.trans (v.segment _ hu).le)).elim
  obtain ⟨l, hl, key, tm, low⟩ := hb m.loc
  have eq := unique v hl hit key (tm.trans time)
  refine ⟨added.valid, added.valid.causal d new_mem, ?_, ?_⟩
  · intro z hz
    rcases mem_add.mp hz with rfl | hz
    · exact ⟨hb, m, hit, rfl, rfl, rfl, time, eq ▸ low⟩
    · exact h.copies z hz
  · intro z hz
    rcases mem_add.mp hz with rfl | hz
    · exact le_rfl
    · exact (h.ceiling z hz).trans (advances added).le

structure Future (S T : Mem n V) (a : View n) : Prop where
  grows : S ⊆ T
  late : ∀ m ∈ T, m ∉ S → a m.loc < m.time

theorem Future.refl : Future S S a := ⟨le_rfl, fun _ h no => (no h).elim⟩

theorem Future.trans (h : Future S T a) (k : Future T U b) (le : a ≤ b) : Future S U a := by
  refine ⟨h.grows.trans k.grows, fun m hm no => ?_⟩
  by_cases hit : m ∈ T
  · exact h.late m hit no
  · exact (le _).trans_lt (k.late m hm hit)

theorem Future.add (gt : a m.loc < m.time) : Future S (extend S m) a :=
  ⟨old_mem, fun _ h no => (mem_add.mp h).resolve_right no ▸ gt⟩

theorem Shadows.raise (v : ValidMem μ) (ha : Down μ a) (hb : Down μ b) (le : a ≤ b)
    (h : Shadows μ S a) : ∃ T, Shadows μ T b ∧ Future S T a := by
  have path := interpolate v ha hb le
  clear le hb
  suffices a ≤ b ∧ ∃ T, Shadows μ T b ∧ Future S T a from this.2
  induction path with
  | refl => exact ⟨le_rfl, S, h, .refl⟩
  | @tail c b _ step ih =>
    obtain ⟨low, T, t, future⟩ := ih
    obtain ⟨down, m, hit, adv, update⟩ := step
    have lt : c (shadow m b).loc < (shadow m b).time := by simpa [Msg.time, shadow, update] using adv
    refine ⟨low.trans ?_, _, t.add v down hit adv update, future.trans (.add lt) low⟩
    intro i
    by_cases eq : i = m.loc
    · subst i; exact lt.le
    · simp [update, eq]

end SSA.RAInterference.Proofs
