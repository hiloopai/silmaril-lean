module

public import Silmaril.SSA.SeparationInstitution.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution

open Silmaril.Logic.Separation (Resource)
open Silmaril.SSA.SeparationInstitution

variable {R : Resource} {S X : Type} {m : Process R S X}
  {I : S → Set R.carrier} {P : Set R.carrier} {Q : X → Set R.carrier}

private theorem lift_owned {P' F J : Set R.carrier} (h : P ⊆ P') :
    R.sep (R.sep P F) J ⊆ R.sep (R.sep P' F) J :=
  R.sep_mono (R.sep_mono h le_rfl) le_rfl

theorem safe_stable (m : Process R S X) (I : S → Set R.carrier) (Q : X → Set R.carrier) :
    m.Stable I Q (m.safe I Q) := by
  constructor
  · rintro c x h a ⟨A, hA, ha⟩
    exact hA.exits h ha
  · rintro c s w F ⟨af, i, h, ⟨a, f, j, ⟨A, hA, ha⟩, hf⟩, hi⟩
    exact hA.fault (F := F) ⟨af, i, h, ⟨a, f, j, ha, hf⟩, hi⟩
  · rintro c s w c' s' w' F ⟨af, i, h, ⟨a, f, j, ⟨A, hA, ha⟩, hf⟩, hi⟩ e
    exact lift_owned (P' := m.safe I Q c') (fun _ hx => ⟨A, hA, hx⟩)
      (hA.step (F := F) ⟨af, i, h, ⟨a, f, j, ha, hf⟩, hi⟩ e)

theorem safe_iff {c : m.Control} {a : R.carrier} :
    a ∈ m.safe I Q c ↔
      (∀ x, m.exits c x → a ∈ Q x) ∧
      (∀ s f w, w ∈ R.sep (R.sep {a} {f}) (I s) →
        ¬ m.fault c s w ∧ ∀ c' s' w', m.step c s w c' s' w' →
          w' ∈ R.sep (R.sep (m.safe I Q c') {f}) (I s')) := by
  have hs := safe_stable m I Q
  constructor
  · intro ha
    refine ⟨fun _ he => hs.exits he ha, fun s f w hw => ?_⟩
    have hw' := lift_owned (Set.singleton_subset_iff.mpr ha) hw
    exact ⟨hs.fault hw', fun _ _ _ e => hs.step hw' e⟩
  · rintro ⟨hex, hstep⟩
    let A (d : m.Control) : Set R.carrier := {b | b ∈ m.safe I Q d ∨ (d = c ∧ b = a)}
    have inc (d : m.Control) : m.safe I Q d ⊆ A d := fun _ h => .inl h
    refine ⟨A, ?_, .inr ⟨rfl, rfl⟩⟩
    constructor
    · rintro d x e b (hb | ⟨rfl, rfl⟩)
      · exact hs.exits e hb
      · exact hex x e
    · rintro d s w F ⟨bf, i, j, ⟨b, f, k, hb, hf⟩, hi⟩
      rcases hb with hb | ⟨rfl, rfl⟩
      · exact hs.fault (F := F) ⟨bf, i, j, ⟨b, f, k, hb, hf⟩, hi⟩
      · exact (hstep s f w ⟨bf, i, j, ⟨_, f, k, rfl, rfl⟩, hi⟩).1
    · rintro d s w d' s' w' F ⟨bf, i, j, ⟨b, f, k, hb, hf⟩, hi⟩ e
      rcases hb with hb | ⟨rfl, rfl⟩
      · exact lift_owned (inc d') (hs.step (F := F) ⟨bf, i, j, ⟨b, f, k, hb, hf⟩, hi⟩ e)
      · have h := (hstep s f w ⟨bf, i, j, ⟨_, f, k, rfl, rfl⟩, hi⟩).2 d' s' w' e
        exact R.sep_mono (R.sep_mono (inc d') (Set.singleton_subset_iff.mpr hf)) le_rfl h

theorem sound (h : m.Triple I P Q) {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep P F) (I s)) {z : m.Config}
    (run : m.Reaches (m.start, s, w) z) :
    ¬ m.fault z.1 z.2.1 z.2.2 ∧
      ∀ x, m.exits z.1 x → z.2.2 ∈ R.sep (R.sep (Q x) F) (I z.2.1) := by
  obtain ⟨A, hP, hA⟩ := h
  have hz : z.2.2 ∈ R.sep (R.sep (A z.1) F) (I z.2.1) := by
    induction run with
    | refl => exact lift_owned hP hw
    | tail _ e ih => exact hA.step ih e
  exact ⟨hA.fault hz, fun _ he => lift_owned (hA.exits he) hz⟩

theorem frame (h : m.Triple I P Q) (B : Set R.carrier) :
    m.Triple I (R.sep P B) (fun x => R.sep (Q x) B) := by
  obtain ⟨A, hP, hA⟩ := h
  refine ⟨fun c => R.sep (A c) B, R.sep_mono hP le_rfl, ?_, ?_, ?_⟩
  · intro c x he
    exact R.sep_mono (hA.exits he) le_rfl
  · intro c s w F hw
    rw [R.sep_assoc (A c) B F] at hw
    exact hA.fault hw
  · intro c s w c' s' w' F hw e
    rw [R.sep_assoc (A c) B F] at hw
    rw [R.sep_assoc (A c') B F]
    exact hA.step hw e

theorem forkJoin {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Triple I U (fun _ => V)) (hp : m.Triple I P Q) :
    (child.forkJoin m).Triple I (R.sep U P) (fun x => R.sep V (Q x)) := by
  obtain ⟨A, hU, hA⟩ := hc
  obtain ⟨B, hP, hB⟩ := hp
  refine ⟨fun c => R.sep (A c.1) (B c.2), R.sep_mono hU hP, ?_, ?_, ?_⟩
  · intro c x e
    exact R.sep_mono (hA.exits e.1) (hB.exits e.2)
  · rintro ⟨a, b⟩ s w F hw (e | e)
    · rw [R.sep_assoc (A a) (B b) F] at hw
      exact hA.fault hw e
    · rw [R.sep_comm (A a) (B b), R.sep_assoc (B b) (A a) F] at hw
      exact hB.fault hw e
  · rintro ⟨a, b⟩ s w ⟨a', b'⟩ s' w' F hw (⟨e, eq⟩ | ⟨e, eq⟩)
    · change b' = b at eq
      subst b'
      rw [R.sep_assoc (A a) (B b) F] at hw
      rw [R.sep_assoc (A a') (B b) F]
      exact hA.step hw e
    · change a' = a at eq
      subst a'
      rw [R.sep_comm (A a) (B b), R.sep_assoc (B b) (A a) F] at hw
      rw [R.sep_comm (A a) (B b'), R.sep_assoc (B b') (A a) F]
      exact hB.step hw e

theorem seq {first : Process R S Unit} {U : Set R.carrier}
    (h₁ : first.Triple I U (fun _ => P)) (h₂ : m.Triple I P Q) :
    (first.seq m).Triple I U Q := by
  obtain ⟨A, hU, hA⟩ := h₁
  obtain ⟨B, hP, hB⟩ := h₂
  refine ⟨Sum.elim A B, hU, ?_, ?_, ?_⟩
  · rintro (a | b) x e
    · exact e.elim
    · exact hB.exits e
  · rintro (a | b) s w F hw
    · exact hA.fault hw
    · exact hB.fault hw
  · rintro (a | b) s w (a' | b') s' w' F hw e
    · exact hA.step hw e
    · obtain ⟨he, rfl, rfl, rfl⟩ := e
      exact lift_owned ((hA.exits he).trans hP) hw
    · exact e.elim
    · exact hB.step hw e

theorem atomic_iff {bad : S → R.carrier → Prop}
    {update : S → R.carrier → S → R.carrier → Prop} {T : Set R.carrier} :
    (Process.atomic bad update).Triple I P (fun _ => T) ↔
      ∀ s F w, w ∈ R.sep (R.sep P F) (I s) →
        ¬ bad s w ∧ ∀ t v, update s w t v → v ∈ R.sep (R.sep T F) (I t) := by
  constructor
  · rintro ⟨A, hp, h⟩ s F w hw
    have ha := lift_owned hp hw
    refine ⟨fun e => h.fault ha ⟨rfl, e⟩, fun t v e => ?_⟩
    exact lift_owned (h.exits (c := true) (x := ()) rfl) (h.step ha ⟨rfl, rfl, e⟩)
  · intro h
    refine ⟨fun c => cond c T P, le_rfl, ?_, ?_, ?_⟩
    · rintro c x rfl
      exact le_rfl
    · rintro c s w F hw ⟨rfl, e⟩
      exact (h s F w hw).1 e
    · rintro c s w c' s' w' F hw ⟨rfl, rfl, e⟩
      exact (h s F w hw).2 s' w' e

variable {L : Set R.carrier}

private theorem sep_emp (U : Set R.carrier) : R.sep U {R.unit} = U :=
  (R.sep_comm _ _).trans (R.emp_sep _)

theorem acquire (L : Set R.carrier) :
    (Mutex.acquire R).Triple (Mutex.bank R L) {R.unit} (fun _ => L) := by
  apply atomic_iff.mpr
  intro s F w hw
  refine ⟨id, ?_⟩
  rintro t v ⟨rfl, rfl, rfl⟩
  change _ ∈ R.sep (R.sep {R.unit} F) L at hw
  change _ ∈ R.sep (R.sep L F) {R.unit}
  rw [R.emp_sep, R.sep_comm F L] at hw
  rwa [sep_emp]

theorem release_iff (L : Set R.carrier) :
    (Mutex.release R).Triple (Mutex.bank R L) L (fun _ => {R.unit}) ↔ R.sep L L = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh : w ∈ R.sep (R.sep L {R.unit}) (Mutex.bank R L false) := by
      rwa [sep_emp]
    exact (atomic_iff.mp h false _ w hh).1 rfl
  · intro ex
    apply atomic_iff.mpr
    intro s F w hw
    constructor
    · rintro rfl
      change w ∈ R.sep (R.sep L F) L at hw
      rw [R.sep_comm L F, R.sep_assoc, ex] at hw
      obtain ⟨_, _, _, _, he⟩ := hw
      exact he
    · rintro t v ⟨rfl, rfl, rfl⟩
      change _ ∈ R.sep (R.sep L F) {R.unit} at hw
      change _ ∈ R.sep (R.sep {R.unit} F) L
      rw [sep_emp] at hw
      rwa [R.emp_sep, R.sep_comm F L]

theorem critical {body : Process R Bool Unit} {T : Set R.carrier}
    (ex : R.sep L L = ∅)
    (h : body.Triple (Mutex.bank R L) (R.sep L P) (fun _ => R.sep L T)) :
    (Mutex.critical R body).Triple (Mutex.bank R L) P (fun _ => T) := by
  have enter := frame (acquire L) P
  have leave := frame ((release_iff L).mpr ex) T
  rw [R.emp_sep] at enter leave
  exact seq enter (seq h leave)

end Silmaril.Proofs.SSA.SeparationInstitution
