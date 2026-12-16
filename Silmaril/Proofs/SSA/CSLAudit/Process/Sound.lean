module

public import Silmaril.SSA.CSLAudit.Process.Defs

public section

namespace Silmaril.Proofs.SSA.CSLAudit.Process

open Silmaril.SSA.SeparationInstitution
open Silmaril.Logic.Separation (Resource)

variable {R : Resource} {S X : Type} {m : Process R S X}
  {I : S → Set R.carrier} {P : Set R.carrier} {Q : X → Set R.carrier}
  {c : m.Control} {a : R.carrier}

private theorem grow {P' F J : Set R.carrier} (h : P ⊆ P') :
    R.sep (R.sep P F) J ⊆ R.sep (R.sep P' F) J :=
  R.sep_mono (R.sep_mono h le_rfl) le_rfl

private theorem focus {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep P F) (I s)) :
    ∃ b ∈ P, w ∈ R.sep (R.sep {b} F) (I s) := by
  obtain ⟨af, i, j, ⟨b, f, e, hb, hf⟩, hi⟩ := hw
  exact ⟨b, hb, af, i, j, ⟨b, f, e, rfl, hf⟩, hi⟩

/-- Exact unfolding at a single owned resource. -/
theorem must_iff :
    m.Must I Q c a ↔ m.Advances I Q (fun d => {u | m.Must I Q d u}) c a := by
  constructor
  · rintro ⟨now, next⟩
    exact ⟨now.exits, now.fault, now.progress, fun hw e => grow (fun b hb => next _ b hb) (now.step hw e)⟩
  · exact fun h => .intro h (fun _ _ hb => hb)

theorem must_stable (m : Process R S X) (I : S → Set R.carrier) (Q : X → Set R.carrier) :
    m.Stable I Q (fun d => {u | m.Must I Q d u}) := by
  constructor
  · exact fun he _ ha => (must_iff.mp ha).exits _ he
  · intro d s w F hw
    obtain ⟨_, ha, hw⟩ := focus hw
    exact (must_iff.mp ha).fault hw
  · intro d s w d' t v F hw e
    obtain ⟨_, ha, hw⟩ := focus hw
    exact (must_iff.mp ha).step hw e

theorem Total.forget (h : m.Total I P Q) : m.Triple I P Q := by
  exact ⟨_, h, must_stable m I Q⟩

private theorem complete (h : m.Must I Q c a) {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep {a} F) (I s)) :
    Acc (fun v u => m.transition u v) (c, s, w) ∧
      ∃ y x, m.Reaches (c, s, w) y ∧ m.exits y.1 x := by
  induction h generalizing s w with
  | @intro A c a now next ih =>
    have succ (d : m.Control) (t : S) (v : R.carrier) (e : m.step c s w d t v) :
        Acc (fun v u => m.transition u v) (d, t, v) ∧
          ∃ y x, m.Reaches (d, t, v) y ∧ m.exits y.1 x := by
      obtain ⟨b, hb, hv⟩ := focus (now.step hw e)
      exact ih d b hb hv
    refine ⟨.intro _ (fun y e => (succ _ _ _ e).1), ?_⟩
    rcases now.progress hw with ⟨x, hx⟩ | ⟨d, t, v, e⟩
    · exact ⟨_, x, .refl, hx⟩
    · obtain ⟨y, x, run, he⟩ := (succ d t v e).2
      exact ⟨y, x, run.head (show m.transition (c, s, w) (d, t, v) from e), he⟩

/-- At every prefix all further steps are well-founded and some finite
continuation returns. For safety and the framed post use `forget.sound`. -/
theorem Total.completion (h : m.Total I P Q) {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep P F) (I s)) {z : m.Config}
    (run : m.Reaches (m.start, s, w) z) :
    Acc (fun v u => m.transition u v) z ∧
      ∃ y x, m.Reaches z y ∧ m.exits y.1 x := by
  have hz : z.2.2 ∈ R.sep (R.sep {u | m.Must I Q z.1 u} F) (I z.2.1) := by
    induction run with
    | refl => exact grow h hw
    | tail _ e ih =>
      obtain ⟨_, ha, hz⟩ := focus ih
      exact (must_iff.mp ha).step hz e
  obtain ⟨_, ha, hz⟩ := focus hz
  exact complete ha hz

theorem Total.consequence (h : m.Total I P Q) {U : Set R.carrier} {V : X → Set R.carrier}
    (hp : U ⊆ P) (hq : ∀ x, Q x ⊆ V x) : m.Total I U V := by
  suffices ∀ d a, m.Must I Q d a → m.Must I V d a from fun a ha => this _ a (h a (hp ha))
  intro d a ha
  induction ha with
  | intro now _ ih =>
    exact .intro ⟨fun x he => hq x (now.exits x he), now.fault, now.progress, now.step⟩ ih

theorem Total.frame (h : m.Total I P Q) (B : Set R.carrier) :
    m.Total I (R.sep P B) (fun x => R.sep (Q x) B) := by
  have aux (d : m.Control) (u : R.carrier) (hu : m.Must I Q d u) :
      R.sep {u} B ⊆ {v | m.Must I (fun x => R.sep (Q x) B) d v} := by
    induction hu with
    | @intro A d u now _ ih =>
      intro z hz
      have regroup {s w F} (hw : w ∈ R.sep (R.sep {z} F) (I s)) :
          w ∈ R.sep (R.sep {u} (R.sep B F)) (I s) := by
        rw [← R.sep_assoc]
        exact grow (Set.singleton_subset_iff.mpr hz) hw
      refine .intro (A := fun c => R.sep (A c) B) ⟨?_, ?_, ?_, ?_⟩ ?_
      · exact fun x e => R.sep_mono (Set.singleton_subset_iff.mpr (now.exits x e)) le_rfl hz
      · exact fun hw => now.fault (regroup hw)
      · exact fun hw => now.progress (regroup hw)
      · intro s w c t v F hw e
        rw [R.sep_assoc (A c) B F]
        exact now.step (regroup hw) e
      · rintro c v ⟨a, b, j, ha, hb⟩
        exact ih c a ha ⟨a, b, j, rfl, hb⟩
  rintro z ⟨a, b, j, ha, hb⟩
  exact aux _ a (h a ha) ⟨a, b, j, rfl, hb⟩

/-- Interleaving needs no common bound on the lengths of the two branches. -/
theorem Total.forkJoin {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Total I U (fun _ => V)) (hp : m.Total I P Q) :
    (child.forkJoin m).Total I (R.sep U P) (fun x => R.sep V (Q x)) := by
  let J := (child.forkJoin m).Must I (fun x => R.sep V (Q x))
  have aux (c : child.Control) (a : R.carrier) (ha : child.Must I (fun _ => V) c a) :
      ∀ d b, m.Must I Q d b → ∀ z ∈ R.sep {a} {b}, J (c, d) z := by
    induction ha with
    | @intro A c a left nl il =>
      intro d b hb
      induction hb with
      | @intro B d b right nr ir =>
        intro z hz
        have onLeft {s w F} (hw : w ∈ R.sep (R.sep {z} F) (I s)) :
            w ∈ R.sep (R.sep {a} (R.sep {b} F)) (I s) := by
          rw [← R.sep_assoc]
          exact grow (Set.singleton_subset_iff.mpr hz) hw
        have onRight {s w F} (hw : w ∈ R.sep (R.sep {z} F) (I s)) :
            w ∈ R.sep (R.sep {b} (R.sep {a} F)) (I s) := by
          rw [← R.sep_assoc, R.sep_comm {b} {a}, R.sep_assoc {a} {b} F]
          exact onLeft hw
        apply must_iff.mpr
        constructor
        · exact fun x e => R.sep_mono (Set.singleton_subset_iff.mpr (left.exits () e.1))
            (Set.singleton_subset_iff.mpr (right.exits x e.2)) hz
        · exact fun hw e => e.elim (left.fault (onLeft hw)) (right.fault (onRight hw))
        · intro s w F hw
          rcases left.progress (onLeft hw) with ⟨_, he⟩ | ⟨c', t, v, e⟩
          · rcases right.progress (onRight hw) with ⟨x, hx⟩ | ⟨d', t, v, e⟩
            · exact .inl ⟨x, he, hx⟩
            · exact .inr ⟨(c, d'), t, v, .inr ⟨e, rfl⟩⟩
          · exact .inr ⟨(c', d), t, v, .inl ⟨e, rfl⟩⟩
        · rintro s w ⟨c', d'⟩ t v F hw (⟨e, eq⟩ | ⟨e, eq⟩)
          · change d' = d at eq
            subst d'
            have hv := left.step (onLeft hw) e
            rw [← R.sep_assoc] at hv
            apply grow (P := R.sep (A c') {b}) _ hv
            rintro u ⟨a', b', j, ha', hb'⟩
            exact il c' a' ha' d b (.intro right nr) u ⟨a', b', j, rfl, hb'⟩
          · change c' = c at eq
            subst c'
            have hv := right.step (onRight hw) e
            rw [← R.sep_assoc, R.sep_comm (B d') {a}] at hv
            apply grow (P := R.sep {a} (B d')) _ hv
            rintro u ⟨a', b', j, ha', hb'⟩
            exact ir d' b' hb' u ⟨a', b', j, ha', rfl⟩
  rintro z ⟨a, b, j, ha, hb⟩
  exact aux _ a (hc a ha) _ b (hp b hb) z ⟨a, b, j, rfl, rfl⟩

theorem Total.seq {first : Process R S Unit} {U : Set R.carrier}
    (hf : first.Total I U (fun _ => P)) (hp : m.Total I P Q) :
    (first.seq m).Total I U Q := by
  let J := (first.seq m).Must I Q
  have after (d : m.Control) (b : R.carrier) (hb : m.Must I Q d b) : J (.inr d) b := by
    induction hb with
    | intro now _ ih =>
      apply must_iff.mpr
      refine ⟨now.exits, now.fault, ?_, ?_⟩
      · intro s w F hw
        rcases now.progress hw with h | ⟨d, t, v, e⟩
        · exact .inl h
        · exact .inr ⟨.inr d, t, v, e⟩
      · rintro s w (c | d) t v F hw e
        · exact e.elim
        · exact grow (fun b hb => ih d b hb) (now.step hw e)
  have before (c : first.Control) (a : R.carrier) (ha : first.Must I (fun _ => P) c a) :
      J (.inl c) a := by
    induction ha with
    | @intro A c a now _ ih =>
      apply must_iff.mpr
      refine ⟨fun _ h => h.elim, now.fault, ?_, ?_⟩
      · intro s w F hw
        rcases now.progress hw with ⟨_, he⟩ | ⟨d, t, v, e⟩
        · exact .inr ⟨.inr m.start, s, w, he, rfl, rfl, rfl⟩
        · exact .inr ⟨.inl d, t, v, e⟩
      · rintro s w (c' | d) t v F hw e
        · exact grow (fun b hb => ih c' b hb) (now.step hw e)
        · obtain ⟨he, rfl, rfl, rfl⟩ := e
          exact grow (Set.singleton_subset_iff.mpr (after _ _ (hp a (now.exits () he)))) hw
  exact fun a ha => before _ a (hf a ha)

/-- Atomic total correctness adds exactly the existence of an enabled update. -/
theorem total_atomic_iff {bad : S → R.carrier → Prop}
    {update : S → R.carrier → S → R.carrier → Prop} {T : Set R.carrier} :
    (Process.atomic bad update).Total I P (fun _ => T) ↔
      (Process.atomic bad update).Triple I P (fun _ => T) ∧
        ∀ s F w, w ∈ R.sep (R.sep P F) (I s) → ∃ t v, update s w t v := by
  constructor
  · intro h
    refine ⟨Total.forget h, fun s F w hw => ?_⟩
    obtain ⟨a, ha, hw⟩ := focus hw
    rcases (must_iff.mp (h a ha)).progress hw with ⟨x, e⟩ | ⟨d, t, v, e⟩
    · cases e
    · exact ⟨t, v, e.2.2⟩
  · rintro ⟨h, en⟩ a ha
    have done (b : R.carrier) (hb : b ∈ T) :
        (Process.atomic bad update).Must I (fun _ => T) true b := by
      apply must_iff.mpr
      exact ⟨fun _ _ => hb, fun _ e => Bool.noConfusion e.1, fun _ => .inl ⟨(), rfl⟩,
        fun _ e => Bool.noConfusion e.1⟩
    apply must_iff.mpr
    have pre : {a} ⊆ P := Set.singleton_subset_iff.mpr ha
    refine ⟨fun _ e => Bool.noConfusion e, ?_, ?_, ?_⟩
    · exact fun hw e => (Process.atomic_iff.mp h _ _ _ (grow pre hw)).1 e.2
    · intro s w F hw
      obtain ⟨t, v, e⟩ := en s F w (grow pre hw)
      exact .inr ⟨true, t, v, rfl, rfl, e⟩
    · rintro s w d t v F hw ⟨_, rfl, e⟩
      exact grow (fun b hb => done b hb) ((Process.atomic_iff.mp h s F w (grow pre hw)).2 t v e)

/-- A locked mutex with an empty frame is a compatible, blocked start. -/
theorem acquire_not_total (L : Set R.carrier) :
    ¬ (Mutex.acquire R).Total (Mutex.bank R L) {R.unit} (fun _ => L) := by
  intro h
  have hw : R.unit ∈ R.sep (R.sep {R.unit} {R.unit}) (Mutex.bank R L true) := by
    rw [R.emp_sep, R.emp_sep]
    rfl
  obtain ⟨_, _, e⟩ := (total_atomic_iff.mp h).2 true _ _ hw
  cases e.1

/-- One common decomposition at each prefix, for arbitrary stable annotations.
The sibling is part of the frame during an individual step. -/
theorem Stable.forkJoin_prefix {child : Process R S Unit}
    {A : child.Control → Set R.carrier} {B : m.Control → Set R.carrier}
    {V : Unit → Set R.carrier} (hc : child.Stable I V A) (hp : m.Stable I Q B)
    {s : S} {f w : R.carrier} {z : (child.forkJoin m).Config}
    (hw : w ∈ R.sep (R.sep (R.sep (A child.start) (B m.start)) {f}) (I s))
    (run : (child.forkJoin m).Reaches ((child.forkJoin m).start, s, w) z) :
    z.2.2 ∈ R.sep (R.sep (R.sep (A z.1.1) (B z.1.2)) {f}) (I z.2.1) := by
  induction run with
  | refl => exact hw
  | @tail y z _ e ih =>
    rcases e with ⟨e, eq⟩ | ⟨e, eq⟩
    · rw [eq, R.sep_assoc (A z.1.1) (B y.1.2) {f}]
      rw [R.sep_assoc (A y.1.1) (B y.1.2) {f}] at ih
      exact hc.step ih e
    · rw [eq, R.sep_comm (A y.1.1) (B z.1.2), R.sep_assoc (B z.1.2) (A y.1.1) {f}]
      rw [R.sep_comm (A y.1.1) (B y.1.2), R.sep_assoc (B y.1.2) (A y.1.1) {f}] at ih
      exact hp.step ih e

/-- Both threads remain totally correct on compatible parts of the *same*
whole, which also contains the original frame and the current bank. -/
theorem Total.forkJoin_prefix {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Total I U (fun _ => V)) (hp : m.Total I P Q)
    {s : S} {f w : R.carrier} {z : (child.forkJoin m).Config}
    (hw : w ∈ R.sep (R.sep (R.sep U P) {f}) (I s))
    (run : (child.forkJoin m).Reaches ((child.forkJoin m).start, s, w) z) :
    z.2.2 ∈ R.sep (R.sep (R.sep {a | child.Must I (fun _ => V) z.1.1 a}
      {b | m.Must I Q z.1.2 b}) {f}) (I z.2.1) := by
  apply Stable.forkJoin_prefix (must_stable child I (fun _ => V)) (must_stable m I Q) _ run
  exact grow (R.sep_mono (fun a ha => hc a ha) (fun b hb => hp b hb)) hw

end Silmaril.Proofs.SSA.CSLAudit.Process
