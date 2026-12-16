module

public import Silmaril.SSA.AssertionPowerset.Ghost.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Ghost.Proofs

open SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {P F : Set H} {c d : Beh H X}

theorem relate_eq (R : X → Y → Set H) (x : X) (h : H) :
    relate R x h = Catastrophic.defined {p | p.2 = h ∧ h ∈ R x p.1} := by
  apply wp_ext
  intro Q
  simp only [relate, seq, Catastrophic.wp_bind, choose, Catastrophic.wp_defined]
  constructor
  · intro k p hp
    have e := k p hp.1
    simpa [guard, show p.2 ∈ R x p.1 from hp.1.symm ▸ hp.2, ret] using e
  · intro k p hp
    by_cases t : p.2 ∈ R x p.1
    · simpa [guard, t, ret] using k p ⟨hp, hp ▸ t⟩
    · simp [guard, t]

variable [SSA.SepAlg H]

theorem guard_eq_iff : guard (star P Set.univ) c = guard (star P Set.univ) d ↔ Agree P c d := by
  rw [agree_iff]
  constructor
  · intro eq w hw
    simpa [guard, hw] using congrFun eq w
  · intro eq
    funext w
    by_cases p : w ∈ star P Set.univ
    · simp [guard, p, eq w p]
    · simp [guard, p]

theorem assume_seq (P : Set H) (c : Beh H X) :
    seq (assumePart P) (fun _ => c) = guard (star P Set.univ) c := by
  funext h
  by_cases e : h ∈ star P Set.univ
  · simp [seq, assumePart, guard, e, ret]
  · simp only [seq, assumePart, guard, ite_eq_right e]
    exact Catastrophic.bind_empty _

theorem possible_iff {h : H} : h ∈ possible P ↔ ∃ g w, Join h g w ∧ w ∈ star P Set.univ := by
  classical
  simp [possible, wand]

theorem possible_frame (U F P : Set H) : star U F ∩ possible P ⊆ star (U ∩ possible P) F := by
  rintro w ⟨⟨a, f, ha, hf, j⟩, hw⟩
  obtain ⟨g, v, l, hv⟩ := possible_iff.mp hw
  obtain ⟨fg, _, m⟩ := join_assoc j l
  exact ⟨a, f, ⟨ha, possible_iff.mpr ⟨fg, v, m, hv⟩⟩, hf, j⟩

theorem assume_valid (P U : Set H) : Triple U (assumePart P) (fun _ => U ∩ possible P) := by
  intro h hh g w j
  by_cases e : w ∈ star P Set.univ
  · simp only [assumePart, guard, ite_eq_left e, ret, Catastrophic.wp_pure]
    exact ⟨h, ⟨hh, possible_iff.mpr ⟨g, w, j, e⟩⟩, j⟩
  · simp [assumePart, guard, e]

theorem assume_cannot_acquire (h : H) (ne : h ≠ emp) :
    ¬ Triple {emp} (assumePart {h}) (fun _ => {h}) := by
  intro t
  have hw : h ∈ star {h} Set.univ := ⟨_, _, rfl, trivial, join_emp h⟩
  have e := t (Set.mem_singleton emp) h h (join_comm (join_emp h))
  simp only [assumePart, guard, ite_eq_left hw, ret, Catastrophic.wp_pure] at e
  obtain ⟨_, rfl, j⟩ := e
  exact ne (join_cancel j (join_comm (join_emp _)))

theorem inhale_valid (P : Set H) : Triple {emp} (inhale P) (fun _ => P) := by
  rintro _ rfl g w j
  have e := join_func j (join_comm (join_emp g))
  subst w
  exact fun _ k => k

theorem inhale_exact (P : Set H) : Exact {emp} (inhale P) := by
  rintro _ rfl g w j Q
  have e := join_func j (join_comm (join_emp g))
  subst w
  constructor
  · rintro h x a ⟨b, hb, jb⟩ v jv
    exact h (x, v) ⟨b, hb, join_func (join_emp b) jb ▸ jv⟩
  · rintro k ⟨x, v⟩ ⟨a, ha, ja⟩
    exact k x a ⟨a, ha, join_emp a⟩ v ja

theorem inhale_agree (e : Agree P c d) :
    Agree {emp} (seq (inhale P) (fun _ => c)) (seq (inhale P) (fun _ => d)) :=
  agree_seq (inhale_valid P) (fun _ _ _ _ _ => rfl) (fun _ => e)

theorem inhale_at (uniq : P.Subsingleton) {a g w : H} (ha : a ∈ P) (j : Join a g w) :
    inhale P g = Catastrophic.pure (PUnit.unit, w) := by
  apply wp_ext
  intro Q
  rw [Catastrophic.wp_pure]
  constructor
  · exact fun k => k _ ⟨a, ha, j⟩
  · rintro q ⟨⟨⟩, v⟩ ⟨b, hb, jv⟩
    rw [uniq hb ha] at jv
    have ev : w = v := join_func j jv
    exact ev ▸ q

theorem inhale_agree_iff (uniq : P.Subsingleton) :
    Agree {emp} (seq (inhale P) (fun _ => c)) (seq (inhale P) (fun _ => d)) ↔ Agree P c d := by
  refine ⟨?_, inhale_agree⟩
  intro e a ha g w j
  simpa [seq, inhale_at uniq ha j] using e emp rfl g g (join_comm (join_emp g))

theorem possible_pure (p : Prop) : possible { _h : H | p } = { _h | p } := by
  ext h
  rw [possible_iff]
  exact ⟨fun ⟨_, _, _, _, _, t, _, _⟩ => t,
    fun t => ⟨emp, h, join_emp h, h, emp, t, trivial, join_emp h⟩⟩

theorem possible_emp (P : Set H) : emp ∈ possible P ↔ P.Nonempty := by
  rw [possible_iff]
  exact ⟨fun ⟨_, _, _, a, _, ha, _, _⟩ => ⟨a, ha⟩,
    fun ⟨a, ha⟩ => ⟨a, a, join_comm (join_emp _), a, emp, ha, trivial, join_emp _⟩⟩

theorem check_eq_ret {Q : Post H PUnit} (t : Triple F (checkPart P) Q) :
    Agree F (checkPart P) (ret .unit) ∧ Exact F (checkPart P) := by
  have e : Agree F (checkPart P) (ret .unit) := by
    intro h hh g w j
    by_cases p : w ∈ star P Set.univ
    · simp [checkPart, p]
    · have safe := ((Catastrophic.wp_iff _).mp (t hh g w j)).1
      simp [checkPart, p] at safe
  refine ⟨e, ?_⟩
  intro h hh g w j R
  rw [e h hh g w j, ret, Catastrophic.wp_pure]
  have localEq : checkPart P h = Catastrophic.pure (.unit, h) := e h hh emp h (join_emp h)
  constructor
  · rintro r ⟨⟩ a o v k
    rw [Out, localEq] at o
    have eq : a = h := congrArg Prod.snd o
    subst a
    rwa [join_func k j]
  · intro f
    exact f .unit h (by rw [Out, localEq]; rfl) w j

variable {L V : Type} [DecidableEq L]

theorem contents {l : L} {v : V} {w : Heap L V} :
    w ∈ star {Heap.cell l v} Set.univ ↔ w.get l = some v := by
  constructor
  · rintro ⟨_, g, rfl, _, j⟩
    rw [(Heap.union_cell.mp j).2, Heap.get_put]
  · intro eq
    exact ⟨_, w.put l none, rfl, trivial, Heap.union_cell.mpr
      ⟨Heap.get_put .., by rw [Heap.put_put, ← eq, Heap.put_get]⟩⟩

theorem cell_unique {l : L} {u v : V} (F : Set (Heap L V)) :
    star {Heap.cell l u} Set.univ ∩ star {Heap.cell l v} F ⊆
      star {h | u = v ∧ h = Heap.cell l v} F := by
  rintro w ⟨hu, a, g, eq, hg, j⟩
  have hv := contents.mp (show w ∈ star {Heap.cell l v} Set.univ from ⟨a, g, eq, trivial, j⟩)
  exact ⟨a, g, ⟨Option.some.inj ((contents.mp hu).symm.trans hv), eq⟩, hg, j⟩

theorem possible_cell (l : L) (v : V) :
    Set.range (Heap.cell l) ∩ possible {Heap.cell l v} ⊆ {Heap.cell l v} := by
  rintro _ ⟨⟨a, rfl⟩, h⟩
  obtain ⟨g, w, j, hw⟩ := possible_iff.mp h
  have ha := contents.mp (show w ∈ star {Heap.cell l a} Set.univ from ⟨_, g, rfl, trivial, j⟩)
  rw [Option.some.inj (ha.symm.trans (contents.mp hw))]
  rfl

theorem bare_equality_unsound (l : L) (v : V) :
    let c := assumePart {Heap.cell l v}
    Triple {emp} c (fun _ => {emp}) ∧ c emp = ⊥ ∧ ¬ Agree {emp} c ⊥ ∧ ¬ Exact {emp} c := by
  let c := assumePart {Heap.cell l v}
  have bare : c emp = ⊥ := by simp [c, assumePart, guard, contents, show (emp : Heap L V).get l = none from rfl]
  have whole : c (Heap.cell l v) ≠ ⊥ := by
    have h : Heap.cell l v ∈ star {Heap.cell l v} Set.univ := ⟨_, _, rfl, trivial, join_emp _⟩
    intro e
    have q := congrArg (Catastrophic.wp (fun _ => False)) e
    simp [c, assumePart, guard, h, ret] at q
  refine ⟨triple_mono (assume_valid _ _) le_rfl (fun _ => Set.inter_subset_left),
    bare, fun e => whole (e _ rfl _ _ (join_comm (join_emp _))), ?_⟩
  intro e
  apply whole
  apply wp_ext
  intro Q
  rw [e emp rfl _ _ (join_comm (join_emp _))]
  have impossible (x a) : ¬ Out c emp x a := by rw [Out, bare]; exact id
  exact iff_of_true (fun x a o => (impossible x a o).elim) Catastrophic.wp_bot

end Silmaril.SSA.AssertionPowerset.Ghost.Proofs
