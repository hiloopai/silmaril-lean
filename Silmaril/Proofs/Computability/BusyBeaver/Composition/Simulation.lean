module

public import Silmaril.Computability.BusyBeaver.Composition.Defs
import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Proofs

open Turing Function Relation

private theorem reaches_iff_iter {X : Type} (f : X → Option X) (a b : X) :
    StateTransition.Reaches f a b ↔
      ∃ n, (fun s : Option X => s.bind f)^[n] (some a) = some b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail c d _ hd ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simpa [iterate_succ_apply', hn] using hd⟩
  · rintro ⟨n, h⟩
    induction n generalizing b with
    | zero =>
      cases Option.some.inj h
      exact ReflTransGen.refl
    | succ n ih =>
      rw [iterate_succ_apply'] at h
      cases e : (fun s : Option X => s.bind f)^[n] (some a) with
      | none => simp [e] at h
      | some c => exact (ih c e).tail (by simpa [e] using h)

theorem eval_dom_iff_iter_none {X : Type} (f : X → Option X) (a : X) :
    (StateTransition.eval f a).Dom ↔
      ∃ n, (fun s : Option X => s.bind f)^[n] (some a) = none := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨r, h⟩ := StateTransition.mem_eval.mp hb
    obtain ⟨n, hn⟩ := (reaches_iff_iter f a b).mp r
    exact ⟨n + 1, by simp [iterate_succ_apply', hn, h]⟩
  · rintro ⟨n, h⟩
    induction n with
    | zero => cases h
    | succ n ih =>
      rw [iterate_succ_apply'] at h
      cases e : (fun s : Option X => s.bind f)^[n] (some a) with
      | none => exact ih e
      | some b =>
        exact ⟨b, StateTransition.mem_eval.mpr
          ⟨(reaches_iff_iter f a b).mpr ⟨n, e⟩, by simpa [e] using h⟩⟩

variable {Q A : Type} [Inhabited A]

private theorem runFrom_iter (m : Machine Q A) (c : Config Q A) (n : Nat) :
    m.runFrom n c = (fun s : Option (Config Q A) => s.bind m.step)^[n] (some c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [m.runFrom_succ_last, iterate_succ_apply', ← ih]

theorem haltTimeFrom_dom_iff_runFrom_none (m : Machine Q A) (c : Config Q A) :
    (m.haltTimeFrom c).Dom ↔ ∃ n, m.runFrom n c = none := by
  classical
  rw [m.haltTimeFrom_dom_iff]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, ((m.firstHaltFrom_iff_first_none c n).mp h).1⟩
  · intro h
    exact ⟨Nat.find h, (m.firstHaltFrom_iff_first_none c (Nat.find h)).mpr
      ⟨Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩⟩

theorem machine_eval_dom (m : Machine Q A) (c : Config Q A) :
    (StateTransition.eval m.step c).Dom ↔ (m.haltTimeFrom c).Dom := by
  simp only [eval_dom_iff_iter_none, haltTimeFrom_dom_iff_runFrom_none, runFrom_iter]

end Silmaril.Computability.BusyBeaver.Composition.Proofs
