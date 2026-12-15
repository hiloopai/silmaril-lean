module

public import Silmaril.SSA.SeparationInstitution.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Process

/-! # Safety, interleaving, and transfer of mutex ownership -/

public section

namespace Silmaril.SSA.SeparationInstitution

open Silmaril.Logic.Separation (Resource)

variable {R : Resource} {S X : Type} {m : Process R S X}
  {I : S → Set R.carrier} {P : Set R.carrier} {Q : X → Set R.carrier}

namespace Process

/-- The greatest safety predicate is itself a valid proof annotation. -/
theorem safe_stable (m : Process R S X) (I : S → Set R.carrier) (Q : X → Set R.carrier) :
    m.Stable I Q (m.safe I Q) :=
  Proofs.SSA.SeparationInstitution.safe_stable m I Q

/-- Exact one-step characterization with a single owned part and an arbitrary
concrete frame. Only compatible compositions are tested. -/
theorem safe_iff {c : m.Control} {a : R.carrier} :
    a ∈ m.safe I Q c ↔
      (∀ x, m.exits c x → a ∈ Q x) ∧
      (∀ s f w, w ∈ R.sep (R.sep {a} {f}) (I s) →
        ¬ m.fault c s w ∧ ∀ c' s' w', m.step c s w c' s' w' →
          w' ∈ R.sep (R.sep (m.safe I Q c') {f}) (I s')) :=
  Proofs.SSA.SeparationInstitution.safe_iff

theorem triple_iff_safe : m.Triple I P Q ↔ P ⊆ m.safe I Q m.start :=
  ⟨fun ⟨A, hp, hA⟩ _ ha => ⟨A, hA, hp ha⟩,
    fun hp => ⟨m.safe I Q, hp, m.safe_stable I Q⟩⟩

/-- No reachable prefix faults. Every observed return restores the invariant
and the original frame. Take a singleton frame for exact preservation. -/
theorem Triple.sound (h : m.Triple I P Q) {s : S} {w : R.carrier} {F : Set R.carrier}
    (hw : w ∈ R.sep (R.sep P F) (I s)) {z : m.Config}
    (run : m.Reaches (m.start, s, w) z) :
    ¬ m.fault z.1 z.2.1 z.2.2 ∧
      ∀ x, m.exits z.1 x → z.2.2 ∈ R.sep (R.sep (Q x) F) (I z.2.1) :=
  Proofs.SSA.SeparationInstitution.sound h hw run

theorem Triple.consequence (h : m.Triple I P Q) {U : Set R.carrier}
    {V : X → Set R.carrier} (hp : U ⊆ P) (hq : ∀ x, Q x ⊆ V x) : m.Triple I U V := by
  obtain ⟨A, ha, st⟩ := h
  exact ⟨A, hp.trans ha, fun he => (st.exits he).trans (hq _), st.fault, st.step⟩

theorem Triple.frame (h : m.Triple I P Q) (B : Set R.carrier) :
    m.Triple I (R.sep P B) (fun x => R.sep (Q x) B) :=
  Proofs.SSA.SeparationInstitution.frame h B

/-- The two threads share an invariant but own separate parts. -/
theorem Triple.forkJoin {child : Process R S Unit} {U V : Set R.carrier}
    (hc : child.Triple I U (fun _ => V)) (hp : m.Triple I P Q) :
    (child.forkJoin m).Triple I (R.sep U P) (fun x => R.sep V (Q x)) :=
  Proofs.SSA.SeparationInstitution.forkJoin hc hp

theorem Triple.seq {first : Process R S Unit} {U : Set R.carrier}
    (h₁ : first.Triple I U (fun _ => P)) (h₂ : m.Triple I P Q) :
    (first.seq m).Triple I U Q :=
  Proofs.SSA.SeparationInstitution.seq h₁ h₂

/-- Necessary and sufficient obligations for an atomic instruction. -/
theorem atomic_iff {bad : S → R.carrier → Prop}
    {update : S → R.carrier → S → R.carrier → Prop} {T : Set R.carrier} :
    (atomic bad update).Triple I P (fun _ => T) ↔
      ∀ s F w, w ∈ R.sep (R.sep P F) (I s) →
        ¬ bad s w ∧ ∀ t v, update s w t v → v ∈ R.sep (R.sep T F) (I t) :=
  Proofs.SSA.SeparationInstitution.atomic_iff

end Process

namespace Mutex

theorem acquire_triple (L : Set R.carrier) :
    (acquire R).Triple (bank R L) {R.unit} (fun _ => L) :=
  Proofs.SSA.SeparationInstitution.acquire L

/-- With an explicit fault on double release, exclusivity is necessary as
well as sufficient. The invariant can contain an exclusive ghost token. -/
theorem release_iff (L : Set R.carrier) :
    (release R).Triple (bank R L) L (fun _ => {R.unit}) ↔ R.sep L L = ∅ :=
  Proofs.SSA.SeparationInstitution.release_iff L

theorem critical_triple {body : Process R Bool Unit} {L T : Set R.carrier}
    (ex : R.sep L L = ∅)
    (h : body.Triple (bank R L) (R.sep L P) (fun _ => R.sep L T)) :
    (critical R body).Triple (bank R L) P (fun _ => T) :=
  Proofs.SSA.SeparationInstitution.critical ex h

end Mutex
end Silmaril.SSA.SeparationInstitution
