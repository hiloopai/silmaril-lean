module

public import Silmaril.Logic.Hoare.Fragment.Behavior

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment


namespace Proofs

open Behavior Semantics.Operational Calco2019.Examples.SetModels
universe u
variable {X Y Z : Type u}

theorem bind_done (m : Behavior X) : m.bind done = m := by
  have e : resume (done (X := X)) = pure (f := NonemptyPowerset) := by
    funext z
    rcases z with _ | (_ | _) <;> rfl
  unfold Behavior.bind
  rw [e, bind_pure]

theorem bind_assoc (m : Behavior X) (k : X → Behavior Y) (g : Y → Behavior Z) :
    (m.bind k).bind g = m.bind (fun x => (k x).bind g) := by
  unfold Behavior.bind
  rw [LawfulMonad.bind_assoc]
  congr 1
  funext z
  rcases z with _ | (_ | _)
  · exact spin_bind g
  · rfl
  · exact trap_bind g

theorem all_bind (m : Behavior X) (k : X → Behavior Y) (f n : Prop) (Q : Y → Prop) :
    (m.bind k).all f n Q ↔ m.all f n (fun x => (k x).all f n Q) := by
  have h (z : Option (Outcome X)) : (resume k z).all f n Q ↔
      accepts f n (fun x => (k x).all f n Q) z := by
    rcases z with _ | (_ | _)
    · exact all_spin _ _ _
    · rfl
    · exact all_trap _ _ _
  constructor
  · intro e z hz
    exact (h z).1 (fun w hw => e w (Elgot.Nondet.mem_bind_iff.mpr ⟨z, hz, hw⟩))
  · intro e w hw
    obtain ⟨z, hz, h'⟩ := Elgot.Nondet.mem_bind_iff.mp hw
    exact (h z).2 (e z hz) w h'

theorem all_mono (m : Behavior X) (f n : Prop) {Q R : X → Prop}
    (h : ∀ x, Q x → R x) : m.all f n Q → m.all f n R := by
  intro e z hz
  rcases z with _ | (x | _)
  · exact e _ hz
  · exact h x (e _ hz)
  · exact e _ hz

theorem total_iff (m : Behavior X) (Q : X → Prop) :
    m.total Q ↔ m.liberal Q ∧ m.progress := by
  constructor
  · intro e
    constructor
    · rintro (_ | (x | _)) h <;> first | exact e _ h | trivial
    · rintro (_ | (x | _)) h <;> first | exact e _ h | trivial
  · rintro ⟨hl, ht⟩ (_ | (x | _)) h <;> first | exact hl _ h | exact ht _ h

theorem total_has_exit (m : Behavior X) {Q : X → Prop} (h : m.total Q) :
    ∃ x, some (.returned x) ∈ m.val.run ∧ Q x := by
  obtain ⟨(_ | (x | _)), hz⟩ := m.property
  · exact (h _ hz).elim
  · exact ⟨x, hz, h _ hz⟩
  · exact (h _ hz).elim

end Proofs
end Silmaril.Logic.Hoare.Fragment
